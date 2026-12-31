module

public import CoreLean.NearDerivDecay
public import CoreLean.SA2h
public import CoreLean.WilsonLoop.Core.DerivedMembership

/-!
# The explicit conditions of a representative of the space

Core `lem:space-pairs`, `lem:minimiser-moves`, Supplement `lem:free-field-pairs`: on an interior
domain every site of the domain lies in the layer of the scale `m` of the pair, so that the
conditions (E1), (E3), (E4) of Core `def:evaluation-pairs` are bounds in the one unit `a_m`. A
representative of `𝔘^c_m(X̂; α₀, α₁)` whose real part is the gauge field of the pair, with forms
`K`, `ψ`, `p` of a second entry which agrees with that of the pair at the interior bonds,
satisfies them with any factors `d` with `α₀ ≤ d_m ρ₀,m`, `α₁ ≤ d_m ρ₁,m` and with the size `γ` of
the forms at most `d_m ρ₀,m/C_J`.

## Main statements

* `PairData.explicitConditions_of_rep`: the explicit conditions, with given forms of the second
  entry on a set containing the domain.
* `PairData.exists_explicitConditions_of_rep`: the same with the forms of the representative.

## Implementation notes

`PairData.exists_forms_of_rep` (Core/DerivedMembership.lean) is the case `d = 1/4` of
`PairData.exists_explicitConditions_of_rep`, with the validity of the radii and a bound on the
side of the torus, which the argument here does not use (the Hölder boxes are read at their first
site, `RetainedSmallField.left_mem_pairBox`).

## References

* Core `def:evaluation-pairs`, `lem:space-pairs`, `lem:minimiser-moves`, `def:pair-space`.
* Supplement `lem:free-field-pairs`.
-/

@[expose] public section

open Set
open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean

namespace WilsonLoop

open Lattices SeqDom SequenceAverages SequenceOperators RetainedGauge RetainedVariational
  PairConcrete LatticePaths SpaceStability MovedPlaquette RetainedSmallField WalkFamilies

variable {N : ℕ} [NeZero N] {S : SeqDom} {G : GaugeGroup N} {hG : G.LieInput}
  {Q : PairSetting hG S}

omit [NeZero N] in
/-- On an interior domain every site of the domain lies in the layer of the scale of the pair. -/
theorem PairData.IsInterior.inLayer_eq {P : PairData S N} (hint : P.IsInterior)
    (hanti : ∀ i < P.j, P.Ω (i + 1) ⊆ P.Ω i) {m : ℕ} {x : Site (SequenceAverages.N0 S)}
    (hx : InLayer S P.Ω P.j m x) (hxX : x ∈ fineSet S P.X) : m = P.j := by
  have hs := Lattices.sp_pos (k := S.k) S.Lpos P.j
  have hh : InLayer S P.Ω P.j P.j x :=
    ⟨le_rfl, hint _ hxX _ (by rw [dist_self]; positivity), fun h ↦ (lt_irrefl _ h).elim⟩
  exact hx.le.antisymm (inLayer_le le_rfl hanti (fun _ _ ↦ subset_rfl) hh hx)

/-- **The explicit conditions of a representative of the space on an interior domain** (Core
`lem:space-pairs`, `lem:minimiser-moves`, Supplement `lem:free-field-pairs`, the verification of
(E1), (E3), (E4)): if the pair `q` on the bonds of `X` is `P.Ub` there, and with the gauge field
`P.U` as the real part and the form `A'` is a representative of `𝔘^c_m(X; α₀, α₁)`, and the forms
`K`, `ψ`, `p` of the size `γ` on a set `Y ⊇ X` give a second entry `J` which is that of the pair at
the interior bonds of `X`, then the explicit conditions hold with the factors `d` if
`α₀ ≤ d_m ρ₀,m`, `α₁ ≤ d_m ρ₁,m` and `γ ≤ d_m ρ₀,m / C_J`. -/
theorem PairData.explicitConditions_of_rep {P : PairData S N}
    (hanti : ∀ i < P.j, P.Ω (i + 1) ⊆ P.Ω i) (hint : P.IsInterior)
    (hU : ∀ μ x, P.U μ x ∈ G.carrier) (hUb : ∀ μ x, P.Ub μ x ∈ G.complexified)
    {q : RetainedSmallField.PairOn (N := N) S P.X}
    (h1 : q.1 = restrictSupport S (fineSet S P.X) P.Ub) {α₀ α₁ γ₀ : ℝ}
    {A' : XBonds S P.X → Matrix (Fin N) (Fin N) ℂ}
    (hq : PairSpaceRep Q P.j P.X α₀ α₁ γ₀ q (restrictSupport S (fineSet S P.X) P.U) A')
    {Y : Set (Tor (ellT S.L S.mT))} (hXY : P.X ⊆ Y) {γ : ℝ} {J : Form1 N (SequenceAverages.N0 S)}
    {K : Form2 N (SequenceAverages.N0 S)} {ψ : Form0 N (SequenceAverages.N0 S)}
    {p : Form1 N (SequenceAverages.N0 S)} (hD : DivergenceFormsOn S hG Q.βd Y P.U P.j γ J K ψ p)
    (hJ : ∀ μ x, IsInteriorBond S (fineSet S P.X) μ x → P.J μ x = J μ x)
    {d ρ₀ ρ₁ : ℕ → ℝ} {CJ : ℝ} (hα₀ : α₀ ≤ d P.j * ρ₀ P.j) (hα₁ : α₁ ≤ d P.j * ρ₁ P.j)
    (hγ : γ ≤ d P.j * (ρ₀ P.j / CJ)) :
    ExplicitConditions S G Q.βd P.Ω P.j P.X d ρ₀ ρ₁ CJ P.Ub P.J P.U (formValue S P.X A') K ψ p := by
  have hsj := Lattices.sp_pos (k := S.k) S.Lpos P.j
  have hf : fineSet S P.X ⊆ fineSet S Y := preimage_mono hXY
  have hlay {m : ℕ} {x : Site (SequenceAverages.N0 S)} (hx : InLayer S P.Ω P.j m x)
      (hxX : x ∈ fineSet S P.X) : m = P.j := hint.inLayer_eq hanti hx hxX
  -- the configurations on the bonds of the domain
  have hVU := supportedConfigValue_restrict_apply P.X P.U
  have hVUb (μ x) (hx : x ∈ bondsOf (fineSet S P.X) μ) : pairConfig S q μ x = P.Ub μ x := by
    change supportedConfigValue S (fineSet S P.X) q.1 μ x = _
    rw [h1]
    exact supportedConfigValue_restrict_apply P.X P.Ub μ x hx
  have hα₁0 : 0 ≤ α₁ :=
    (mul_nonneg hsj.le (supOn_nonneg fun _ ↦ norm_nonneg _)).trans hq.form_sup
  refine
    { rep := fun μ x hx ↦ ?_
      real_mem := hU
      pair_mem := hUb
      form_mem := fun μ x hx ↦ by rw [formValue_on S _ hx]; exact hq.form_mem _
      plaq_real := fun m x hx μ ν hne hP ↦ ?_
      plaq_pair := fun m x hx μ ν hne hP ↦ ?_
      form_sup := fun m x hx μ hb ↦ ?_
      form_grad := fun m x hx μ ν hP ↦ ?_
      K_mem := fun μ ν x hne hP ↦ hD.K_mem μ ν x hne (plaqIn_mono S hf hP)
      ψ_mem := fun x hx ↦ hD.ψ_mem x (hf hx)
      p_mem := fun μ x hI ↦ hD.p_mem μ x (interior_mono S hf hI)
      K_skew := fun μ ν x hne hP ↦ hD.K_skew μ ν x hne (plaqIn_mono S hf hP)
      second := fun μ x hI ↦ (hJ μ x hI).trans (hD.eq μ x (interior_mono S hf hI))
      K_sup := fun m x hx μ ν hne hP ↦ ?_
      K_holder := fun m x hx μ ν x' γ' hne hbox hxx hd hγ' ↦ ?_
      ψ_sup := fun m x hx hxX ↦ ?_
      ψ_holder := fun m x hx x' γ' hbox hxx hd hγ' ↦ ?_
      p_sup := fun m x hx μ hI ↦ ?_ }
  · have h3 := hq.rep ⟨(μ, x), hx⟩
    rw [h1] at h3
    rw [formValue_on S _ hx]
    exact h3
  · obtain rfl := hlay hx hP.1
    rw [← plaq_congr_of_plaqIn hVU hP]
    exact (hq.real_plaq μ ν x hne hP).trans (mul_le_mul_of_nonneg_right hα₀ (sq_nonneg _))
  · obtain rfl := hlay hx hP.1
    rw [← plaq_congr_of_plaqIn hVUb hP]
    exact (hq.plaq_bound μ ν x hne hP).trans (mul_le_mul_of_nonneg_right hα₀ (sq_nonneg _))
  · obtain rfl := hlay hx hb.1
    exact (formValue_le hq.form_sup hb.1 hb.2).trans hα₁
  · obtain rfl := hlay hx hP.1
    have e : Transports.gradU (aC S) P.U (formValue S P.X A') (μ, ν) x =
        Transports.gradU (aC S) (supportedConfigValue S (fineSet S P.X)
          (restrictSupport S (fineSet S P.X) P.U)) (formValue S P.X A') (μ, ν) x := by
      simp only [Transports.gradU, Dfw, hVU μ x ⟨hP.1, hP.2.1⟩]
    rw [e]
    exact (((le_div_iff₀' (pow_pos hsj 2)).1 ((supOn_le_iff (div_nonneg hα₁0 (sq_nonneg _))).1
      ((le_div_iff₀' (pow_pos hsj 2)).2 hq.form_grad) (μ, ν, x) hP)).trans hα₁)
  · obtain rfl := hlay hx hP.1
    exact (div_K_le hD hne (plaqIn_mono S hf hP)).trans hγ
  · obtain rfl := hlay hx (hbox (left_mem_pairBox S _ (by simp [squareOffsets]) x x'))
    exact (div_K_holder_le hD hne (hbox.trans hXY) hxx hd hγ').trans hγ
  · obtain rfl := hlay hx hxX
    exact (div_ψ_le hD (hf hxX)).trans hγ
  · obtain rfl := hlay hx (hbox (left_mem_pairBox S _ (by simp [siteOffsets]) x x'))
    exact (div_ψ_holder_le hD (hbox.trans hXY) hxx hd hγ').trans hγ
  · obtain rfl := hlay hx hI.1.1
    exact (div_p_le hD (interior_mono S hf hI)).trans hγ

/-- **The explicit conditions of a representative of the space on an interior domain**, with the
forms of the second entry of the representative (`PairData.explicitConditions_of_rep`): the
representative of `𝔘^c_m(X; α₀, α₁)` has a second entry of the size `γ₀` at the scale `m` with
respect to the gauge field `P.U`, and the conditions hold with the factors `d` if
`α₀ ≤ d_m ρ₀,m`, `α₁ ≤ d_m ρ₁,m` and `γ₀ ≤ d_m ρ₀,m / C_J`. -/
theorem PairData.exists_explicitConditions_of_rep {P : PairData S N} (hk : P.j ≤ S.k)
    (hanti : ∀ i < P.j, P.Ω (i + 1) ⊆ P.Ω i) (hint : P.IsInterior)
    (hU : ∀ μ x, P.U μ x ∈ G.carrier) (hUb : ∀ μ x, P.Ub μ x ∈ G.complexified)
    {q : RetainedSmallField.PairOn (N := N) S P.X}
    (h1 : q.1 = restrictSupport S (fineSet S P.X) P.Ub)
    (h2 : ∀ b : XBonds S P.X, IsInteriorBond S (fineSet S P.X) b.val.1 b.val.2 →
      q.2 b = P.J b.val.1 b.val.2) {α₀ α₁ γ₀ : ℝ} {A' : XBonds S P.X → Matrix (Fin N) (Fin N) ℂ}
    (hq : PairSpaceRep Q P.j P.X α₀ α₁ γ₀ q (restrictSupport S (fineSet S P.X) P.U) A')
    {d ρ₀ ρ₁ : ℕ → ℝ} {CJ : ℝ} (hα₀ : α₀ ≤ d P.j * ρ₀ P.j) (hα₁ : α₁ ≤ d P.j * ρ₁ P.j)
    (hγ₀ : γ₀ ≤ d P.j * (ρ₀ P.j / CJ)) :
    ∃ K ψ p, ExplicitConditions S G Q.βd P.Ω P.j P.X d ρ₀ ρ₁ CJ P.Ub P.J P.U
      (formValue S P.X A') K ψ p := by
  have hsj := Lattices.sp_pos (k := S.k) S.Lpos P.j
  obtain ⟨-, K, ψ, p, hD⟩ : IsOfSize S hG Q.βd P.X P.U P.j γ₀ (formValue S P.X q.2) := by
    have h3 := isOfSize_restrict S hG Q.βd_pos.le subset_rfl le_rfl hk
      (fun μ x hx ↦ (supportedConfigValue_restrict_apply P.X P.U μ x hx).symm)
      (J' := formValue S P.X q.2) (fun _ _ _ ↦ rfl) hq.second_size
    rwa [div_self hsj.ne', one_pow, one_mul] at h3
  exact ⟨K, ψ, p, P.explicitConditions_of_rep hanti hint hU hUb h1 hq subset_rfl hD
    (fun μ x hI ↦ by rw [← h2 ⟨(μ, x), hI.1⟩ hI, formValue_on S q.2 hI.1]) hα₀ hα₁ hγ₀⟩

end WilsonLoop

end CoreLean
