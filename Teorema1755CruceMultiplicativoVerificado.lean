import Teorema1755CruceMultiplicativo
import Mathlib.Data.ZMod.Basic
import Mathlib.Data.Matrix.Mul
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.LinearCombination

/-!
# Teorema #1755 de MILO — Objetivo Lake verificado, puente algebraico y Teorema Maestro
## `cruce` (Sección 8.197 — Proyecciones firmadas y órdenes simultáneos)

Complementa el extracto puro `Teorema1755CruceMultiplicativo.lean` con:
1. `cruce_generalizado_escalar_1755`: extensión a escalares arbitrarios
   `x^i * u^j = α ∧ y^i * v^j = β → A^i * B^j = α^b * β^c` (mostrando que `#1755` es el núcleo unitario `α = β = 1`).
2. `puente_proyecciones_firmadas_1755`: enlace exacto con las proyecciones firmadas `C ± j D`
   de la Sección 8.197 (`F * C^2 + 2 * m * D * (j * R) = 0`, `C = R * y`, `y^3 = -16 m^2 W`, `Z = y^2 + 4 F^2 W y`).
3. `necesidad_hipotesis_cruce_1755`: contraejemplos explícitos que prueban la necesidad
   de `hx`, de `hy` y de la conmutatividad del anillo (contraejemplo matricial `2 × 2`).
4. `testigos_aritmeticos_cruce_1755`: testigos certificados en `ZMod 13` y en `ZMod 169`
   con las bases exactas `(152, 3, 131, 61)` de la Sección 8.197.
5. `teorema_maestro_1755_cruce_multiplicativo`: conjunción maestra del paquete.
-/

namespace CuadradosMagicos3x3.Teorema1755

/-- Motor 1 (Generalización escalar): en todo anillo conmutativo `K`, si `x^b * y^c = A`,
`u^b * v^c = B`, `x^i * u^j = α` y `y^i * v^j = β`, entonces `A^i * B^j = α^b * β^c`. -/
theorem cruce_generalizado_escalar_1755 {K : Type*} [CommRing K]
    (x y u v A B α β : K) (b c i j : ℕ)
    (h : x ^ b * y ^ c = A) (k : u ^ b * v ^ c = B)
    (hx : x ^ i * u ^ j = α) (hy : y ^ i * v ^ j = β) :
    A ^ i * B ^ j = α ^ b * β ^ c := by
  rw [← h, ← k, mul_pow, mul_pow, pow_right_comm x b i,
    pow_right_comm y c i, pow_right_comm u b j, pow_right_comm v c j]
  calc
    _ = (x ^ i * u ^ j) ^ b * (y ^ i * v ^ j) ^ c := by simp only [mul_pow]; ring
    _ = α ^ b * β ^ c := by rw [hx, hy]

/-- Motor 2 (Puente algebraico con las proyecciones firmadas de la Sección 8.197):
bajo `C = R * y`, `F * C^2 + 2 * m * D * (j * R) = 0` (`IsUnit R`), `y^3 = -16 m^2 W` y
`Z = y^2 + 4 F^2 W y`, se obtienen las dos proyecciones firmadas `2 m (C ± j D) = R (2 m y ∓ F y^2)`
y su producto `(2 m y - F y^2) * (2 m y + F y^2) = 4 m^2 Z`. -/
theorem puente_proyecciones_firmadas_1755 {K : Type*} [CommRing K]
    (m F R C D j y Z W : K)
    (hc : C = R * y)
    (he : F * C ^ 2 + 2 * m * D * (j * R) = 0)
    (hr : IsUnit R)
    (eZ : Z = y ^ 2 + 4 * F ^ 2 * W * y)
    (hm : y ^ 3 = -16 * m ^ 2 * W) :
    2 * m * (C + j * D) = R * (2 * m * y - F * y ^ 2) ∧
    2 * m * (C - j * D) = R * (2 * m * y + F * y ^ 2) ∧
    (2 * m * y - F * y ^ 2) * (2 * m * y + F * y ^ 2) = 4 * m ^ 2 * Z := by
  rw [hc] at he ⊢
  refine ⟨?_, ?_, ?_⟩
  · apply hr.mul_right_inj.mp
    linear_combination he
  · apply hr.mul_right_inj.mp
    linear_combination -he
  · rw [eZ]
    linear_combination -F ^ 2 * y * hm

def matX : Matrix (Fin 2) (Fin 2) ℤ :=
  Matrix.of fun i j =>
    match i.val, j.val with
    | 0, 0 => 1
    | 0, 1 => 1
    | 1, 0 => 0
    | _, _ => 1

def matY : Matrix (Fin 2) (Fin 2) ℤ :=
  Matrix.of fun i j =>
    match i.val, j.val with
    | 0, 0 => 1
    | 0, 1 => 0
    | 1, 0 => 1
    | _, _ => 1

/-- Motor 3 (Necesidad de hipótesis):
- Si falla `hy` (`y^i * v^j ≠ 1`), con `x = u = v = 1, y = 2, b = c = i = j = 1` se tiene `A^i * B^j = 2 ≠ 1`.
- Si falla `hx` (`x^i * u^j ≠ 1`), con `x = 2, u = y = v = 1, b = c = i = j = 1` se tiene `A^i * B^j = 2 ≠ 1`.
- Si falla la conmutatividad en `Matrix (Fin 2) (Fin 2) ℤ`, para `X = [[1, 1], [0, 1]]` y `Y = [[1, 0], [1, 1]]`
  se demuestra formalmente `(X * Y) ^ 2 ≠ X ^ 2 * Y ^ 2`. -/
theorem necesidad_hipotesis_cruce_1755 :
    (((1 : ℤ) ^ 1 * 2 ^ 1 = 2 ∧ (1 : ℤ) ^ 1 * 1 ^ 1 = 1 ∧ (1 : ℤ) ^ 1 * 1 ^ 1 = 1 ∧
      (2 : ℤ) ^ 1 * 1 ^ 1 ≠ 1) ∧
     ((2 : ℤ) ^ 1 * 1 ^ 1 = 2 ∧ (1 : ℤ) ^ 1 * 1 ^ 1 = 1 ∧ (1 : ℤ) ^ 1 * 1 ^ 1 = 1 ∧
      (2 : ℤ) ^ 1 * 1 ^ 1 ≠ 1) ∧
     ((matX * matY) ^ 2 ≠ matX ^ 2 * matY ^ 2)) := by
  refine ⟨by decide, by decide, ?_⟩
  intro hEq
  have h01 := congr_fun (congr_fun hEq 0) 1
  simp [sq, Matrix.mul_apply, Fin.sum_univ_two, matX, matY] at h01

private lemma pow39_eq_one_of_pow3 {a c : ZMod 169}
    (h3 : a ^ 3 = c) (h13 : c ^ 2 * c ^ 2 * c ^ 2 * c ^ 2 * c ^ 2 * c ^ 2 * c = 1) :
    a ^ 39 = 1 := by
  have hpow : a ^ 39 = (a ^ 3) ^ 13 := by ring
  rw [hpow, h3]
  have h13' : c ^ 13 = c ^ 2 * c ^ 2 * c ^ 2 * c ^ 2 * c ^ 2 * c ^ 2 * c := by ring
  rw [h13']
  exact h13

/-- Motor 4 (Testigos aritméticos en `ZMod 13` y `ZMod 169` de la Sección 8.197):
- En `ZMod 13`: `9 * 3 = 1` y `4 * 10 = 1`, luego para todo `(b, c) : ℕ × ℕ` se cumple
  `(9^b * 4^c) * (3^b * 10^c) = 1`.
- En `ZMod 169`: las bases exactas `(152, 3, 131, 61)` de 8.197 satisfacen `152^39 * 3^39 = 1`
  y `131^39 * 61^39 = 1`, y en `(b, c) = (3, 3)` producen `A = B = 40` con `40^39 * 40^39 = 1`. -/
theorem testigos_aritmeticos_cruce_1755 :
    (∀ b c : ℕ, ((9 : ZMod 13) ^ b * (4 : ZMod 13) ^ c) ^ 1 *
                ((3 : ZMod 13) ^ b * (10 : ZMod 13) ^ c) ^ 1 = 1) ∧
    ((152 : ZMod 169) ^ 39 * (3 : ZMod 169) ^ 39 = 1 ∧
     (131 : ZMod 169) ^ 39 * (61 : ZMod 169) ^ 39 = 1 ∧
     (152 : ZMod 169) ^ 3 * (131 : ZMod 169) ^ 3 = (40 : ZMod 169) ∧
     (3 : ZMod 169) ^ 3 * (61 : ZMod 169) ^ 3 = (40 : ZMod 169) ∧
     (40 : ZMod 169) ^ 39 * (40 : ZMod 169) ^ 39 = 1) := by
  refine ⟨?_, ?_⟩
  · intro b c
    exact cruce (9 : ZMod 13) 4 3 10 _ _ b c 1 1 rfl rfl (by decide) (by decide)
  · have h152 : (152 : ZMod 169) ^ 39 = 1 :=
      pow39_eq_one_of_pow3 (c := 157) (by decide) (by decide)
    have h3 : (3 : ZMod 169) ^ 39 = 1 :=
      pow39_eq_one_of_pow3 (c := 27) (by decide) (by decide)
    have h131 : (131 : ZMod 169) ^ 39 = 1 :=
      pow39_eq_one_of_pow3 (c := 53) (by decide) (by decide)
    have h61 : (61 : ZMod 169) ^ 39 = 1 :=
      pow39_eq_one_of_pow3 (c := 14) (by decide) (by decide)
    have hA : (152 : ZMod 169) ^ 3 * (131 : ZMod 169) ^ 3 = (40 : ZMod 169) := by decide
    have hB : (3 : ZMod 169) ^ 3 * (61 : ZMod 169) ^ 3 = (40 : ZMod 169) := by decide
    have h152_3 : (152 : ZMod 169) ^ 39 * (3 : ZMod 169) ^ 39 = 1 := by rw [h152, h3, one_mul]
    have h131_61 : (131 : ZMod 169) ^ 39 * (61 : ZMod 169) ^ 39 = 1 := by rw [h131, h61, one_mul]
    have h40 : (40 : ZMod 169) ^ 39 * (40 : ZMod 169) ^ 39 = 1 :=
      cruce (152 : ZMod 169) 131 3 61 40 40 3 3 39 39 hA hB h152_3 h131_61
    exact ⟨h152_3, h131_61, hA, hB, h40⟩

/-- Teorema Maestro del paquete `#1755`: reúne el Teorema `#1755` (`cruce`), su generalización
escalar, el puente de proyecciones firmadas de 8.197, los contraejemplos de necesidad y los
testigos en `ZMod 13` y `ZMod 169`. -/
theorem teorema_maestro_1755_cruce_multiplicativo :
    (∀ {K : Type} [CommRing K] (x y u v A B : K) (b c i j : ℕ),
      x ^ b * y ^ c = A → u ^ b * v ^ c = B →
      x ^ i * u ^ j = 1 → y ^ i * v ^ j = 1 → A ^ i * B ^ j = 1) ∧
    (∀ {K : Type} [CommRing K] (x y u v A B α β : K) (b c i j : ℕ),
      x ^ b * y ^ c = A → u ^ b * v ^ c = B →
      x ^ i * u ^ j = α → y ^ i * v ^ j = β → A ^ i * B ^ j = α ^ b * β ^ c) ∧
    (∀ {K : Type} [CommRing K] (m F R C D j y Z W : K),
      C = R * y → F * C ^ 2 + 2 * m * D * (j * R) = 0 → IsUnit R →
      Z = y ^ 2 + 4 * F ^ 2 * W * y → y ^ 3 = -16 * m ^ 2 * W →
      2 * m * (C + j * D) = R * (2 * m * y - F * y ^ 2) ∧
      2 * m * (C - j * D) = R * (2 * m * y + F * y ^ 2) ∧
      (2 * m * y - F * y ^ 2) * (2 * m * y + F * y ^ 2) = 4 * m ^ 2 * Z) ∧
    ((((1 : ℤ) ^ 1 * 2 ^ 1 = 2 ∧ (1 : ℤ) ^ 1 * 1 ^ 1 = 1 ∧ (1 : ℤ) ^ 1 * 1 ^ 1 = 1 ∧
      (2 : ℤ) ^ 1 * 1 ^ 1 ≠ 1) ∧
     ((2 : ℤ) ^ 1 * 1 ^ 1 = 2 ∧ (1 : ℤ) ^ 1 * 1 ^ 1 = 1 ∧ (1 : ℤ) ^ 1 * 1 ^ 1 = 1 ∧
      (2 : ℤ) ^ 1 * 1 ^ 1 ≠ 1) ∧
     ((matX * matY) ^ 2 ≠ matX ^ 2 * matY ^ 2))) ∧
    ((∀ b c : ℕ, ((9 : ZMod 13) ^ b * (4 : ZMod 13) ^ c) ^ 1 *
                 ((3 : ZMod 13) ^ b * (10 : ZMod 13) ^ c) ^ 1 = 1) ∧
     ((152 : ZMod 169) ^ 39 * (3 : ZMod 169) ^ 39 = 1 ∧
      (131 : ZMod 169) ^ 39 * (61 : ZMod 169) ^ 39 = 1 ∧
      (152 : ZMod 169) ^ 3 * (131 : ZMod 169) ^ 3 = (40 : ZMod 169) ∧
      (3 : ZMod 169) ^ 3 * (61 : ZMod 169) ^ 3 = (40 : ZMod 169) ∧
      (40 : ZMod 169) ^ 39 * (40 : ZMod 169) ^ 39 = 1)) := by
  exact ⟨fun x y u v A B b c i j h k hx hy => cruce x y u v A B b c i j h k hx hy,
         fun x y u v A B α β b c i j h k hx hy =>
           cruce_generalizado_escalar_1755 x y u v A B α β b c i j h k hx hy,
         fun m F R C D j y Z W hc he hr eZ hm =>
           puente_proyecciones_firmadas_1755 m F R C D j y Z W hc he hr eZ hm,
         necesidad_hipotesis_cruce_1755,
         testigos_aritmeticos_cruce_1755⟩

#print axioms cruce_generalizado_escalar_1755
#print axioms puente_proyecciones_firmadas_1755
#print axioms necesidad_hipotesis_cruce_1755
#print axioms testigos_aritmeticos_cruce_1755
#print axioms teorema_maestro_1755_cruce_multiplicativo

end CuadradosMagicos3x3.Teorema1755
