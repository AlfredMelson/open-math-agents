import {chromium} from 'playwright';
import {rolldown} from 'rolldown';
import assert from 'node:assert/strict';
const build = await rolldown({input:'./tests/shield-browser.jsx',platform:'browser',transform:{define:{'process.env.NODE_ENV':'"production"'}},resolve:{alias:{'@':process.cwd()}}});
const {output}=await build.generate({format:'iife'});
await build.close();
const browser=await chromium.launch();
try {
for(const width of [320,1280]){
  const page=await browser.newPage({viewport:{width,height:800}});
  const errors=[];
  page.on('pageerror',e=>errors.push(String(e)));
  const canary='SENSITIVE-DIAGNOSTIC';
  await page.route('**/*',async r=>{
    const u=new URL(r.request().url());
    if(u.pathname==='/') return r.fulfill({contentType:'text/html',body:'<main id="app"></main>'});
    if(u.pathname!=='/api/shield') return r.abort();
    const [key,id]=[...u.searchParams][0];
    const json=key==='releases'?['a'.repeat(64)]:
      id==='mo-2'?{pending:0,checking:0,verified:0,published:0}:
      {pending:3,checking:1,verified:1,published:1,notes:canary,innerHTML:'<b>secret</b>'};
    return r.fulfill({status:id==='mo-3'?503:200,json});
  });
  await page.goto('https://fixture.invalid/');
  await page.addScriptTag({content:output[0].code});
  const section=page.getByRole('region',{name:'Protected submissions'});
  await section.waitFor({timeout:3000});
  assert.match(await page.getByRole('status').innerText(),/3 awaiting review/);
  assert.match(await page.getByRole('status').innerText(),/1 passed automated checks/);
  assert.match(await section.innerText(),/Publication requires independent source review/);
  assert.ok(!(await page.content()).includes(canary));
  assert.ok(await page.evaluate(()=>document.documentElement.scrollWidth<=innerWidth));
  await page.keyboard.press('Tab');
  assert.match(await page.evaluate(()=>document.activeElement.getAttribute('href')),/published=a{64}$/);
  await page.evaluate(()=>window.render('mo-2'));
  await section.waitFor({state:'detached',timeout:3000});
  await page.evaluate(()=>window.render('mo-3'));
  await page.getByText('Protected submission counts are unavailable.').waitFor({timeout:3000});
  assert.deepEqual(errors,[]);
  console.log('PASS',width,'region, public counts, focus, route change, failed fetch and canary');
  await page.close();
}
}finally{await browser.close();}
