# Teorema #1755 de MILO — Ley de Cruce Multiplicativo de Exponentes para Proyecciones Firmadas
# MILO Theorem #1755 — Multiplicative Exponent-Crossing Law for Signed Projections

**Autor / Author:** Guillermo Antonio Rojas Avilés (MILO, Honda, Tolima, Colombia — https://cuadradosmagicos3x3.com/)  
**Identificador Lean 4:** `CuadradosMagicos3x3.Teorema1755.cruce`  
**Fuente interna / Internal source:** `FORMAL_N3/Firmada_8_197.lean` (L36–L43, Sección 8.197)  
**Verificación formal / Formal verification:** Lean `4.36.0` + Mathlib (`fc4f59e577feb1a4956671bc04ac18aaaf8cd842`), `EXIT_CODE_PURO = 0`, `EXIT_CODE_VERIFICADO = 0`, `0 sorry`, `0 sorryAx`, sin `native_decide`, solo axiomas estándar (`[propext, Quot.sound]`).

---

## Español

### Resumen científico
En el problema abierto del cuadrado mágico de cuadrados perfectos $3 \times 3$ en el dominio estrictamente positivo ($+z^2 > 0$, $z \in \mathbb{Z}_{>0}$, 8 sumas mágicas iguales a $3E$, primitividad), los Niveles 1 y 2 ($\omega(E) \le 2$) están cerrados incondicionalmente. En el Nivel 3 ($N_3$, $E = p^{2a} q^{2b} r^{2c}$), la Sección `8.197` (rama $c = 2$, Subcaso B inverso $J = 1, t = -3$) reduce las congruencias módulo $p^n$ a proyecciones firmadas $A = x^b y^c$ y $B = u^b v^c$ con exponentes desconocidos $(b, c) \in \mathbb{N}^2$.

El **Teorema `#1755`** (`cruce`) demuestra incondicionalmente que, sobre **cualquier anillo conmutativo $K$**:
$$x^b y^c = A,\quad u^b v^c = B,\quad x^i u^j = 1,\quad y^i v^j = 1 \;\Longrightarrow\; A^i B^j = 1,$$
eliminando por completo los exponentes $(b, c)$. El paquete incluye además la generalización escalar $A^i B^j = \alpha^b \beta^c$, el puente exacto con las proyecciones firmadas de la Sección `8.197`, contraejemplos de necesidad (incluyendo el fallo en anillos no conmutativos $M_2(\mathbb{Z})$) y testigos aritméticos exactos en $\mathbb{Z}/13\mathbb{Z}$ y $\mathbb{Z}/169\mathbb{Z}$.

### Delimitación honesta del alcance
El Teorema `#1755` y sus motores estructurales quedan certificados incondicionalmente en Lean 4.36.0 + Mathlib. **El cierre global del Subcaso B inverso ($t = -3$), el cierre global de Nivel 3 ($N_3$) y el problema general $9/9$ con $\omega(E) \ge 4$ permanecen abiertos.**

---

## English

### Scientific Summary
In the open $3 \times 3$ magic square of squares problem in the strictly positive domain ($+z^2 > 0$, $z \in \mathbb{Z}_{>0}$, 8 magic sums equal to $3E$, primitivity), Levels 1 and 2 ($\omega(E) \le 2$) are unconditionally closed in MILO. At Level 3 ($N_3$, $E = p^{2a} q^{2b} r^{2c}$), Section `8.197` (branch $c = 2$, inverse Subcase B $J = 1, t = -3$) reduces congruences modulo $p^n$ to signed projections $A = x^b y^c$ and $B = u^b v^c$ with unknown exponents $(b, c) \in \mathbb{N}^2$.

**Theorem `#1755`** (`cruce`) proves unconditionally over **any commutative ring $K$** that:
$$x^b y^c = A,\quad u^b v^c = B,\quad x^i u^j = 1,\quad y^i v^j = 1 \;\Longrightarrow\; A^i B^j = 1,$$
completely eliminating $(b, c)$. The package also certifies the scalar generalization $A^i B^j = \alpha^b \beta^c$, the signed-projection bridge of Section `8.197`, sharpness counterexamples (including non-commutativity in $M_2(\mathbb{Z})$), and arithmetic witnesses in $\mathbb{Z}/13\mathbb{Z}$ and $\mathbb{Z}/169\mathbb{Z}$.

### Honest Scope
Theorem `#1755` and its structural engines are unconditionally certified in Lean 4.36.0 + Mathlib. **Global closure of inverse Subcase B ($t = -3$), Level 3 ($N_3$), and the general $9/9$ problem ($\omega(E) \ge 4$) remain open.**

---

## Contenido del paquete (12 archivos / 12 files)
1. `Articulo_Cientifico_Teorema_1755.pdf` y `Articulo_Cientifico_Teorema_1755.tex`
2. `Demostracion_Completa_Teorema_1755.pdf` y `Demostracion_Completa_Teorema_1755.tex`
3. `README.md`
4. `Teorema1755CruceMultiplicativo.lean` (extracto puro del Teorema `#1755`)
5. `Teorema1755CruceMultiplicativoVerificado.lean` (generalización escalar, puente 8.197, necesidad, testigos y Teorema Maestro)
6. `VERIFICACION_FINAL_LEAN.txt` y `verificacion_lean_registro.txt`
7. `lakefile.lean`, `lake-manifest.json` y `lean-toolchain`
