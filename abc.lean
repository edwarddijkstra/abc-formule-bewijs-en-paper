import Mathlib

/-!
# De abc-formule

Formalisering van het bewijs uit `bewijs_abc_formule.tex`.
De kern is dezelfde als bij kwadraatafsplitsen:
`(2ax + b)² - D = 4a(ax² + bx + c)` met `D = b² - 4ac`.
-/

/-- Geval `D > 0` (en ook `D = 0`): de oplossingen zijn `(-b ± √D) / (2a)`. -/
theorem abc_formule (a b c x : ℝ) (ha : a ≠ 0) (hD : 0 ≤ b ^ 2 - 4 * a * c) :
    a * x ^ 2 + b * x + c = 0 ↔
      x = (-b + Real.sqrt (b ^ 2 - 4 * a * c)) / (2 * a) ∨
      x = (-b - Real.sqrt (b ^ 2 - 4 * a * c)) / (2 * a) := by
  have hs : Real.sqrt (b ^ 2 - 4 * a * c) ^ 2 = b ^ 2 - 4 * a * c := Real.sq_sqrt hD
  have h2a : (2 * a) ≠ 0 := mul_ne_zero two_ne_zero ha
  have h4a : (4 * a) ≠ 0 := mul_ne_zero four_ne_zero ha
  -- kwadraatafsplitsen, geschreven als ontbinding in factoren
  have key : 4 * a * (a * x ^ 2 + b * x + c) =
      (2 * a * x + b - Real.sqrt (b ^ 2 - 4 * a * c)) *
      (2 * a * x + b + Real.sqrt (b ^ 2 - 4 * a * c)) := by
    linear_combination hs
  constructor
  · intro h
    have hprod : (2 * a * x + b - Real.sqrt (b ^ 2 - 4 * a * c)) *
        (2 * a * x + b + Real.sqrt (b ^ 2 - 4 * a * c)) = 0 := by
      rw [← key, h, mul_zero]
    rcases mul_eq_zero.mp hprod with h1 | h1
    · left
      rw [eq_div_iff h2a]
      linear_combination h1
    · right
      rw [eq_div_iff h2a]
      linear_combination h1
  · rintro (h | h)
    · rw [eq_div_iff h2a] at h
      have h1 : 2 * a * x + b - Real.sqrt (b ^ 2 - 4 * a * c) = 0 := by
        linear_combination h
      have h0 : 4 * a * (a * x ^ 2 + b * x + c) = 0 := by
        rw [key, h1, zero_mul]
      exact (mul_eq_zero.mp h0).resolve_left h4a
    · rw [eq_div_iff h2a] at h
      have h1 : 2 * a * x + b + Real.sqrt (b ^ 2 - 4 * a * c) = 0 := by
        linear_combination h
      have h0 : 4 * a * (a * x ^ 2 + b * x + c) = 0 := by
        rw [key, h1, mul_zero]
      exact (mul_eq_zero.mp h0).resolve_left h4a

/-- Geval `D = 0`: precies één oplossing, `x = -b / (2a)`. -/
theorem abc_formule_D_nul (a b c x : ℝ) (ha : a ≠ 0) (hD : b ^ 2 - 4 * a * c = 0) :
    a * x ^ 2 + b * x + c = 0 ↔ x = -b / (2 * a) := by
  have h2a : (2 * a) ≠ 0 := mul_ne_zero two_ne_zero ha
  have h4a : (4 * a) ≠ 0 := mul_ne_zero four_ne_zero ha
  have key : (2 * a * x + b) ^ 2 = 4 * a * (a * x ^ 2 + b * x + c) := by
    linear_combination hD
  constructor
  · intro h
    have hsq : (2 * a * x + b) ^ 2 = 0 := by rw [key, h, mul_zero]
    have h1 : 2 * a * x + b = 0 := (pow_eq_zero_iff two_ne_zero).mp hsq
    rw [eq_div_iff h2a]
    linear_combination h1
  · intro h
    rw [eq_div_iff h2a] at h
    have h1 : 2 * a * x + b = 0 := by linear_combination h
    have h0 : 4 * a * (a * x ^ 2 + b * x + c) = 0 := by
      rw [← key, h1]
      ring
    exact (mul_eq_zero.mp h0).resolve_left h4a

/-- Geval `D < 0`: geen reële oplossingen. -/
theorem abc_formule_D_negatief (a b c x : ℝ) (hD : b ^ 2 - 4 * a * c < 0) :
    a * x ^ 2 + b * x + c ≠ 0 := by
  intro h
  have key : (2 * a * x + b) ^ 2 = b ^ 2 - 4 * a * c := by
    linear_combination 4 * a * h
  have hnonneg : 0 ≤ (2 * a * x + b) ^ 2 := sq_nonneg _
  linarith

-- Controle: Lean drukt per stelling af op welke axioma's ze steunt.
-- Alleen `propext`, `Classical.choice` en `Quot.sound` (en geen `sorryAx`)
-- betekent dat het bewijs volledig is.
#print axioms abc_formule
#print axioms abc_formule_D_nul
#print axioms abc_formule_D_negatief
