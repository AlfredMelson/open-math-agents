import { env } from "cloudflare:workers";
import { forward } from "@/lib/shield";

export const dynamic = "force-dynamic";
export const GET = (req: Request) => forward(req, env);
export const POST = GET;
