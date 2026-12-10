"""Rebuild the inventory from the mathematical library roots and source audits."""
from pathlib import Path
import re
import tomllib

project = Path(__file__).resolve().parents[1]
config = tomllib.loads((project / "lakefile.toml").read_text())
library = next(lib for lib in config["lean_lib"] if lib["name"] == "GlmnResearch")
rows = []
total = 0
for module in sorted(library["roots"]):
    path = Path(library["srcDir"]) / (module.replace(".", "/") + ".lean")
    audits = []
    for line, text in enumerate((project / path).read_text().splitlines(), 1):
        match = re.match(r"^#print\s+axioms\s+(\S+)", text)
        if match:
            audits.append((line, match.group(1)))
    total += len(audits)
    last = "—"
    if audits:
        line, name = audits[-1]
        last = f"[{name.rsplit('.', 1)[-1]}](../{path}#L{line})"
    rows.append(f"| [{module}](../{path}) | {len(audits)} | {last} |")

title = ["# Индекс математических модулей Lean", "",
         f"В библиотеке `GlmnResearch` указано {len(rows)} модулей. "
         f"В исходниках найдено {total} команд `#print axioms`. "
         "На каждый модуль дана ссылка и, при наличии, переход к последней команде проверки зависимостей. "
         "Число таких команд характеризует аудит модуля и может отличаться от числа его теорем.", "",
         "[Карта доказательства](README.md) · [Журнал сборки](../build.log)", "",
         "| Модуль | Команд аудита | Последняя проверка в файле |",
         "| --- | ---: | --- |"]
(project / "blueprint/modules.md").write_text("\n".join(title + rows) + "\n")
