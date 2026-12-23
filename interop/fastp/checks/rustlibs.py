"""Use Cargo's artifact paths to link a standalone rustc consumer."""
import json
from pathlib import Path
import subprocess


def libraries(root, names, *args):
    command = ["cargo", "build", "--locked", "--release", "--lib",
               "--message-format=json-render-diagnostics", *args]
    output = subprocess.run(command, cwd=root, stdout=subprocess.PIPE, text=True, check=True)
    paths, externs = set(), {}
    for event in map(json.loads, output.stdout.splitlines()):
        if event["reason"] != "compiler-artifact":
            continue
        for path in map(Path, event["filenames"]):
            if path.suffix == ".rlib":
                paths.add(path.parent)
                name = event["target"]["name"]
                if name in names:
                    externs[name] = path
    flags = []
    for directory in sorted(paths):
        flags.extend(("-L", f"dependency={directory}"))
    for name in names:
        flags.extend(("--extern", f"{name}={externs[name]}"))
    return flags
