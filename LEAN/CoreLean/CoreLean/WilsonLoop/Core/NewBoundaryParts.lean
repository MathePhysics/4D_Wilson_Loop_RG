module

public import CoreLean.WilsonLoop.Core.StepPartsRegular
public import CoreLean.WilsonLoop.Core.NewBoundaryTerm

@[expose] public section

/-!
# The new boundary term as a part

Core, `eq:new-boundary-term` and `prop:boundary-potentials-pairs`: the boundary term of `X` at the scale `n + 1` is `P(X)` minus the new regular terms of `X` and the new
`𝐑`-term of `X`, plus the collected boundary terms.

* `HasPart.newBoundary`: this number has a part if `P(X)` has one, for bounded families of regular and of `𝐑`-terms.
* `re_newBoundary`: its real part is the same number formed with the real part of `P(X)`, if the subtracted and the collected terms are real.

With `BoundaryFamily.exists_ofHasPart` these give the boundary family of the new term with the values which the exponent of the step contains.
-/

open Finset
open scoped Matrix Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean.WilsonLoop

variable {N j : ℕ} {G : GaugeGroup N} {P : Type*} {C : CubeSystem} {n : ℕ} {hk : n < C.k}

open Classical in
/-- **The new boundary term** of a domain `X`: `E` and `R` are the regular and the `𝐑`-terms which are subtracted, `Ro i` the older `𝐑`-terms of the scale `i + 1`, which are
collected at the scale `i + 1 + D (i + 1)`. -/
theorem HasPart.newBoundary {Y W : Finset (Site C.size)} {Rb : Fin j → Set (Fin 4 × Site C.size)} {A : Finset (Site C.size)}
    {𝒜 : ScaleForms N C.size → P → Set (BdArgs N C.size j Y)} {Ω : Type*} {F : Ω → ScaleForms N C.size} {p : Ω → P} {free : Prop} {a : ℂ} {hG : G.LieInput}
    {U : Ω → Config N C.size} {r : Ω → Site C.size → (Matrix (Fin N) (Fin N) ℂ)ˣ} {h : Ω → Fin j → Form1 N C.size} {X : Finset (C.pi (n + 1) hk).Idx}
    {z : Ω → Finset (C.pi (n + 1) hk).Idx → ℂ} {bP : ℝ} (hP : HasPart G W Rb A 𝒜 F p (fun ω => (PairOn.ofCurrent a hG Y (U ω), r ω, h ω)) free (fun ω => z ω X) bP)
    (hXd : X ∈ Cubes.domains (C.pi (n + 1) hk).num) (hXY : (C.pi (n + 1) hk).unionSites X ⊆ Y) {Λ Λi : Finset (Site C.size)}
    -- the regular terms
    (hΛW : (C.pi (n + 1) hk).unionSites X ⊆ Λ → (C.pi (n + 1) hk).unionSites X ⊆ W)
    {E : RegularFamily N (C.pi (n + 1) hk) (C.cells (n + 1) hk)} {𝔘E : PairSets N (C.pi (n + 1) hk)} {E₀ κE : ℝ} (hE : E.IsReadRegular G 𝔘E E₀ κE)
    (hE₀ : 0 ≤ E₀) (hE𝒜 : (C.pi (n + 1) hk).unionSites X ⊆ Λ → ∀ F p, ∀ t ∈ 𝒜 F p, t.1.restrict hXY ∈ 𝔘E X)
    -- the `𝐑`-terms
    {R : RTermFamily N (C.pi (n + 1) hk)} {𝔘R : (X : Finset (C.pi (n + 1) hk).Idx) → Set (PairOn N (R.sites X))} {ρR : CubeGrid C.size} {ϱ κR : ℝ}
    (hR : R.IsBounded G 𝔘R ρR ϱ κR) (hϱ : 0 ≤ ϱ) (hRW : (C.pi (n + 1) hk).unionSites X ⊆ Λi → R.sites X ⊆ W)
    (hR𝒜 : (C.pi (n + 1) hk).unionSites X ⊆ Λi → ∃ hRY : R.sites X ⊆ Y, ∀ F p, ∀ t ∈ 𝒜 F p, t.1.restrict hRY ∈ R.domain X)
    -- the collected terms
    {n' : ℕ} (ℓ : Label C n') {D : ℕ → ℕ} {Ro : (i : Fin n) → RTermFamily N (C.pi (i + 1) (Nat.succ_le_of_lt (i.2.trans hk)))}
    {𝔘o : (i : Fin n) → (X : Finset (C.pi (i + 1) (Nat.succ_le_of_lt (i.2.trans hk))).Idx) → Set (PairOn N ((Ro i).sites X))} {ρo : Fin n → CubeGrid C.size}
    {ϱo : Fin n → ℝ} {κo : ℝ} (hRo : ∀ i, (Ro i).IsBounded G (𝔘o i) (ρo i) (ϱo i) κo) (hϱo : ∀ i : Fin n, 0 ≤ ϱo i)
    (hoW : ∀ i : Fin n, ((i : ℕ) + 1) + D (i + 1) = n + 1 → ∀ X' ∈ Cubes.domains (C.pi (i + 1) (Nat.succ_le_of_lt (i.2.trans hk))).num,
      (C.pi (i + 1) (Nat.succ_le_of_lt (i.2.trans hk))).unionSites X' ⊆ ℓ.innerΛ (i + 1) (Nat.succ_le_of_lt (i.2.trans hk)) →
        (Ro i).sites X' ⊆ (C.pi (n + 1) hk).unionSites X → (Ro i).sites X' ⊆ W)
    (ho𝒜 : ∀ i : Fin n, ((i : ℕ) + 1) + D (i + 1) = n + 1 → ∀ F p, ∀ t ∈ 𝒜 F p, ∀ X' ∈ Cubes.domains (C.pi (i + 1) (Nat.succ_le_of_lt (i.2.trans hk))).num,
      (C.pi (i + 1) (Nat.succ_le_of_lt (i.2.trans hk))).unionSites X' ⊆ ℓ.innerΛ (i + 1) (Nat.succ_le_of_lt (i.2.trans hk)) →
        ∀ hX' : (Ro i).sites X' ⊆ (C.pi (n + 1) hk).unionSites X, t.1.restrict (hX'.trans hXY) ∈ (Ro i).domain X')
    {bC : Fin n → ℝ} (hbC₀ : ∀ i, 0 ≤ bC i)
    (hbC : ∀ i : Fin n, ∀ hD : ((i : ℕ) + 1) + D (i + 1) = n + 1, IsCollectedBound C (Nat.succ_le_of_lt (i.2.trans hk)) hD hk X (ϱo i) κo (bC i)) :
    HasPart G W Rb A 𝒜 F p (fun ω => (PairOn.ofCurrent a hG Y (U ω), r ω, h ω)) free
      (fun ω => newBoundaryTerm (z ω) E R a hG Λ Λi (U ω) X +
        ∑ i : Fin n, if hD : ((i : ℕ) + 1) + D (i + 1) = n + 1 then (Ro i).collectedBoundaryInto ℓ hD hk X (PairOn.ofCurrent a hG ((C.pi (n + 1) hk).unionSites X) (U ω))
          else 0)
      (bP + #((C.cells (n + 1) hk).pointsIn ((C.pi (n + 1) hk).unionSites X ∩ Λi)) * (E₀ * Real.exp (-κE * (C.pi (n + 1) hk).linSize X)) +
        ϱ * Real.exp (-κR * (C.pi (n + 1) hk).linSize X) + ∑ i, bC i) := by
  have hs : (C.cells (n + 1) hk).pointsIn ((C.pi (n + 1) hk).unionSites X ∩ Λi) ⊆ (C.cells (n + 1) hk).pointsIn ((C.pi (n + 1) hk).unionSites X) := fun x hx =>
    CubeGrid.mem_pointsIn.2 (mem_inter.1 (CubeGrid.mem_pointsIn.1 hx)).1
  refine HasPart.add (HasPart.sub (HasPart.sub hP ?_) ?_) (HasPart.sum _ fun i _ => ?_)
  · exact HasPart.ite (mul_nonneg (Nat.cast_nonneg _) (mul_nonneg hE₀ (Real.exp_pos _).le)) fun hc => HasPart.regular hE hXd hXY (hΛW hc) _ hs (hE𝒜 hc)
  · exact HasPart.ite (mul_nonneg hϱ (Real.exp_pos _).le) fun hc => by
      obtain ⟨h1, h2⟩ := hR𝒜 hc
      exact HasPart.rTerm hR hXd h1 (hRW hc) h2
  · by_cases hD : ((i : ℕ) + 1) + D (i + 1) = n + 1
    · exact (HasPart.collected (hRo i) (hϱo i) ℓ hD hk X hXY (hoW i hD) (ho𝒜 i hD) (hbC i hD)).congr (fun ω => by rw [dite_eq_left hD]) le_rfl
    · exact (HasPart.zero G W Rb A 𝒜 F p _ free).congr (fun ω => by rw [dite_eq_right hD]) (hbC₀ i)

open Classical in
/-- **The real part of the new boundary term**: if the terms which are subtracted and those which are collected are real, it is the term formed with the real parts of the
numbers `P(X)`. -/
theorem re_newBoundary {a : ℂ} {hG : G.LieInput} {U : Config N C.size} {X : Finset (C.pi (n + 1) hk).Idx} {z : Finset (C.pi (n + 1) hk).Idx → ℂ}
    {Λ Λi : Finset (Site C.size)} {E : RegularFamily N (C.pi (n + 1) hk) (C.cells (n + 1) hk)} {R : RTermFamily N (C.pi (n + 1) hk)}
    (hE : (C.pi (n + 1) hk).unionSites X ⊆ Λ → ∀ x, (E X (PairOn.ofCurrent a hG _ U) x).im = 0)
    (hR : (C.pi (n + 1) hk).unionSites X ⊆ Λi → (R X (PairOn.ofCurrent a hG _ U)).im = 0) {c : ℂ} (hc : c.im = 0) :
    (((newBoundaryTerm z E R a hG Λ Λi U X + c).re : ℝ) : ℂ) = newBoundaryTerm (fun X => ((z X).re : ℂ)) E R a hG Λ Λi U X + c := by
  have h1 : (if (C.pi (n + 1) hk).unionSites X ⊆ Λ then ∑ x ∈ (C.cells (n + 1) hk).pointsIn ((C.pi (n + 1) hk).unionSites X ∩ Λi),
      E X (PairOn.ofCurrent a hG ((C.pi (n + 1) hk).unionSites X) U) x else 0).im = 0 := by
    split_ifs with h
    · rw [Complex.im_sum]
      exact sum_eq_zero fun x _ => hE h x
    · rfl
  have h2 : (if (C.pi (n + 1) hk).unionSites X ⊆ Λi then R X (PairOn.ofCurrent a hG (R.sites X) U) else 0).im = 0 := by
    split_ifs with h
    · exact hR h
    · rfl
  unfold newBoundaryTerm
  refine Complex.ext ?_ ?_
  · rw [Complex.ofReal_re, Complex.add_re, Complex.sub_re, Complex.sub_re, Complex.add_re, Complex.sub_re, Complex.sub_re, Complex.ofReal_re]
  · rw [Complex.ofReal_im, Complex.add_im, Complex.sub_im, Complex.sub_im, h1, h2, hc, Complex.ofReal_im, sub_zero, sub_zero, add_zero]

end CoreLean.WilsonLoop

end
