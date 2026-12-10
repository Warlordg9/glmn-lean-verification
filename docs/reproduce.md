# Воспроизведение

```bash
git clone https://github.com/Warlordg9/glmn-lean-verification.git
cd glmn-lean-verification
```

[Зафиксированная редакция статьи](../manuscript/README.md) содержит ссылку на коммит с исходником и собранным PDF. Все команды ниже выполняются из корня репозитория.

## Lean

Установите [Elan](https://github.com/leanprover/elan). Файл [lean-toolchain](../lean-toolchain) выбирает Lean `v4.35.0-rc4`. Библиотека использует стандартные модули Lean. Список целей находится в [lakefile.toml](../lakefile.toml).

```bash
lean --version
lake build
lake env leanchecker QuantumKernelCommutativity
lake env lean lean/GlOneOnePositiveLift.lean
lake env lean lean/GlTwoOneSymbolLift.lean
lake env lean lean/HessenbergExteriorLift.lean
```

`leanchecker` заново проверяет экспортированные объявления указанного модуля. При запуске `lean` для исходного файла команды `#print axioms` показывают зависимости проверяемых утверждений. [Журнал полной сборки](../build.log) · [Что проверено и при каких условиях](formalization.md)

## Статья

Понадобится TeX Live с XeLaTeX, Polyglossia и русскими переносами. Соответствующие файлы New Computer Modern находятся в [manuscript/fonts](../manuscript/fonts).

```bash
(
  cd manuscript
  xelatex -interaction=nonstopmode -halt-on-error -jobname=Glmn_Polynomial_Equality polynomial_equality.tex
  xelatex -interaction=nonstopmode -halt-on-error -jobname=Glmn_Polynomial_Equality polynomial_equality.tex
)
```

Второй проход обновляет номера ссылок и оглавление PDF. Результат находится в [manuscript/Glmn_Polynomial_Equality.pdf](../manuscript/Glmn_Polynomial_Equality.pdf).

## Lean Blueprint

Для этой части нужны Python 3.11 или новее, Graphviz с заголовочными файлами, XeLaTeX и latexmk. Сначала соберите библиотеку Lean.

```bash
python3 -m venv .venv
. .venv/bin/activate
python -m pip install leanblueprint==0.0.20
leanblueprint web
leanblueprint checkdecls
leanblueprint pdf
leanblueprint serve
```

`web` строит интерактивный граф, генерирует `blueprint/web` и список имён `blueprint/lean_decls`. `checkdecls` проверяет эти имена в окружении Lean. PDF записывается в `blueprint/print/print.pdf`. `serve` открывает локальный просмотр веб-версии. [Готовый PDF Blueprint](../blueprint/blueprint.pdf)

Для обновления списка модулей после изменений библиотеки выполните `python3 blueprint/module_index.py`.

## Вычисления

[Команды и описание точных расчётов](../verification/README.md)
