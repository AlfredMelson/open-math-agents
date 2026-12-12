import React from "react";
import {createRoot} from "react-dom/client";
import ProtectedActivity from "../components/ProtectedActivity";
const root=createRoot(document.getElementById("app"));
window.render = (name)=>root.render(<><h1>Public problem {name}</h1><ProtectedActivity problem={name}/></>);
window.render("mo-1");
