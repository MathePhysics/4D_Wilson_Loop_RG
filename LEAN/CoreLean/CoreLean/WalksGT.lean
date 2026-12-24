/-
`thm:walks`(iv) of BALABAN_CORE.tex, the transposed terms, in the abstract form of `WalksG`: for a bilinear form `B` for
which `Δ`, the multiplications `h_□` and the local operators `G'_□` are symmetric (the pairing `eq:pairing`,
`lem:walk-factor`(v)), `K'(h) = hΔ - Δh` is antisymmetric, and the transpose of the walk term
`G'_ω = F_{□₀}E_{□₁}⋯E_{□_n}` is `G'^T_ω = (-1)ⁿE'_{□_n}⋯E'_{□₁}F_{□₀}` with `E'_□ = h_□G'_□K'(h_□)`.

* `Epfac`, `walkTermT`, `applyE_append`;
* `B_Kp`, `B_Ffac`, `B_Efac`, `B_applyE`, **`B_walkTerm`**: `B(G'_ωv, w) = B(v, G'^T_ωw)`.
-/
module

public import CoreLean.WalksGL

@[expose] public section

open Finset

noncomputable section

namespace CoreLean
namespace WalksG

section Transposed

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V] [FiniteDimensional ℂ V]
  {D : Type*} [Fintype D]

/-- `E'_□ = h_□G'_□K'(h_□)`. -/
def Epfac (Δ : V →L[ℂ] V) (h G : D → V →L[ℂ] V) (q : D) : V → V := ⇑(h q * G q * Kp Δ (h q))

/-- The transposed term `G'^T_ωw = (-1)^{|ω|}E'_{□_n}(⋯E'_{□₁}(F_{□₀}w))`. -/
def walkTermT (Δ : V →L[ℂ] V) (h G : D → V →L[ℂ] V) (q₀ : D) (l : List D) (w : V) : V :=
  ((-1 : ℂ) ^ l.length) • applyE (Epfac Δ h G) l.reverse (Ffac h G q₀ w)

lemma applyE_append (E : D → V → V) (l₁ l₂ : List D) (w : V) :
    applyE E (l₁ ++ l₂) w = applyE E l₁ (applyE E l₂ w) := by
  induction l₁ with
  | nil => rfl
  | cons q l ih => simp only [List.cons_append, applyE, ih]

variable (B : LinearMap.BilinForm ℂ V) {Δ : V →L[ℂ] V} {h G : D → V →L[ℂ] V}

/-- `K'(h)` is antisymmetric for `B`. -/
lemma B_Kp (hBΔ : ∀ v w, B (Δ v) w = B v (Δ w)) (hBh : ∀ q v w, B (h q v) w = B v (h q w)) (q : D) (v w : V) :
    B (Kp Δ (h q) v) w = -B v (Kp Δ (h q) w) := by
  simp only [Kp, ContinuousLinearMap.sub_apply, ContinuousLinearMap.mul_apply, map_sub, LinearMap.sub_apply]
  rw [hBh, hBΔ, hBΔ, hBh]
  ring

lemma B_Ffac (hBh : ∀ q v w, B (h q v) w = B v (h q w)) (hBG : ∀ q v w, B (G q v) w = B v (G q w))
    (q : D) (v w : V) : B (Ffac h G q v) w = B v (Ffac h G q w) := by
  simp only [Ffac, ContinuousLinearMap.mul_apply]
  rw [hBh, hBG, hBh]

lemma B_Efac (hBΔ : ∀ v w, B (Δ v) w = B v (Δ w)) (hBh : ∀ q v w, B (h q v) w = B v (h q w))
    (hBG : ∀ q v w, B (G q v) w = B v (G q w)) (q : D) (v w : V) :
    B (Efac Δ h G q v) w = -B v (Epfac Δ h G q w) := by
  simp only [Efac, Epfac, ContinuousLinearMap.mul_apply]
  rw [B_Kp B hBΔ hBh, hBG, hBh]

lemma B_applyE (hBΔ : ∀ v w, B (Δ v) w = B v (Δ w)) (hBh : ∀ q v w, B (h q v) w = B v (h q w))
    (hBG : ∀ q v w, B (G q v) w = B v (G q w)) :
    ∀ (l : List D) (v w : V),
      B (applyE (Efac Δ h G) l v) w = (-1 : ℂ) ^ l.length * B v (applyE (Epfac Δ h G) l.reverse w)
  | [], v, w => by simp [applyE]
  | q :: l, v, w => by
    show B (Efac Δ h G q (applyE (Efac Δ h G) l v)) w = _
    rw [B_Efac B hBΔ hBh hBG, B_applyE hBΔ hBh hBG l, List.reverse_cons, applyE_append]
    simp only [List.length_cons, pow_succ, applyE]
    ring

/-- **`B(G'_ωv, w) = B(v, G'^T_ωw)`.** -/
theorem B_walkTerm (hBΔ : ∀ v w, B (Δ v) w = B v (Δ w)) (hBh : ∀ q v w, B (h q v) w = B v (h q w))
    (hBG : ∀ q v w, B (G q v) w = B v (G q w)) (q₀ : D) (l : List D) (v w : V) :
    B (walkTerm Δ h G q₀ l v) w = B v (walkTermT Δ h G q₀ l w) := by
  rw [walkTerm_apply, B_Ffac B hBh hBG, B_applyE B hBΔ hBh hBG, walkTermT, map_smul, smul_eq_mul]

end Transposed

end WalksG
end CoreLean

end
