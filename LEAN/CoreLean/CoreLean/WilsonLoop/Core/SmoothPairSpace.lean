module

public import CoreLean.WilsonLoop.Core.ChangeOfBackground
public import CoreLean.WilsonLoop.Core.PairQuadAdmissible
public import CoreLean.WilsonLoop.Core.PairSpaceInterior
public import CoreLean.WilsonLoop.Core.SmoothPair
public import CoreLean.WilsonLoop.Core.SpaceStabilityII

/-!
# A uniform neighbourhood of the trivial pair — Core `lem:cell-smooth`

## Main statements

* `exists_mem_pairSpace_of_isFieldOfSize` gives the radius ρ₀ of "The third order".
* `exists_mem_pairSpace_line` applies this radius along a complex line.
* `exists_mem_pairSpace_of_isSmoothPairRep` proves membership on the whole box.

## Implementation notes

`prop:space-stability`(ii) asks for a Hölder bound on the first differences of the field.
Its constants are uniform in the exponent and the conditions on the configuration
(including the derived configurations) are independent of that exponent. We choose a
positive exponent so small that the Hölder quotient costs at most a factor two on the
finite lattice. We keep the original exponent for the second entry throughout.

## References

Core `def:pair-space`, `def:smooth-pair`, `lem:cell-smooth`, `prop:space-stability`.
-/

@[expose] public section

open Filter
open scoped Pointwise Matrix.Norms.L2Operator Topology

noncomputable section

namespace CoreLean.WilsonLoop

open Lattices Blocks Transports LatticePaths RetainedSmallField

variable {N : ℕ} {S : Scales} {X : Finset (Site S.size)} {j : ℕ} {ρ : ℝ}

/-- At the identity, the Hölder test on plaquettes follows from the differences at
pairs of plaquettes in the set (Core `eq:local-divergence-size`). -/
private theorem holderBoundOn_plaq_one {K : Form2 N S.size} {β : ℝ}
    (h : ∀ x y μ ν, plaqCorners x μ ν ⊆ X → plaqCorners y μ ν ⊆ X → 0 < d1 x y →
      S.spacing j ^ 2 * ‖K μ ν y - K μ ν x‖ ≤ ρ * ((d1 x y : ℝ) / S.L ^ j) ^ β) :
    HolderBoundOn 1 X X (S.L ^ j) (fun i : Fin 4 × Fin 4 ↦ plaqCell i.1 i.2)
      (fun i ↦ K i.1 i.2) (ρ / S.spacing j ^ 2) β := by
  intro i x y γ _ _ _ h₀ _ hX
  have hx : plaqCorners x i.1 i.2 ⊆ X := plaqCorners_subset_of_forall_plaqCell
    fun z hz ↦ hX z (subset_boxHull _ (Or.inl hz))
  have hy : plaqCorners y i.1 i.2 ⊆ X := by
    refine plaqCorners_subset_of_forall_plaqCell fun z hz ↦ ?_
    have := hX _ (subset_boxHull _ (Or.inr (Set.vadd_mem_vadd_set hz)))
    rwa [vadd_eq_add, ← ofs_ofs, ofs_displacement] at this
  rw [div_mul_eq_mul_div, le_div_iff₀' (sq_pos_of_pos (S.spacing_pos j))]
  simpa [Ad] using h x y i.1 i.2 hx hy h₀

/-- In the trivial background a field with the two supremum bounds is a shift with
bound `4ρ` for some positive exponent (Core `lem:cell-smooth`, "The third order"). -/
theorem IsFieldOfSize.exists_isShiftOfSize_one {A : Form1 N S.size}
    (hA : IsFieldOfSize S 1 X j ρ A) (hρ : 0 ≤ ρ) :
    ∃ β ∈ Set.Ioo (0 : ℝ) 1, IsShiftOfSize S 1 X j β (4 * ρ) A 0 := by
  have hL : 0 < (S.L : ℝ) ^ j := pow_pos (Nat.cast_pos.2 S.L_pos) _
  have hc : Continuous fun b : ℝ ↦ (1 / (S.L : ℝ) ^ j) ^ b :=
    continuous_const.rpow continuous_id fun _ ↦ Or.inl (by positivity)
  have hnear : ∀ᶠ b in 𝓝[>] (0 : ℝ), b ∈ Set.Ioo (0 : ℝ) 1 ∧
      1 / 2 < (1 / (S.L : ℝ) ^ j) ^ b := by
    filter_upwards [Ioo_mem_nhdsGT zero_lt_one,
      (hc.continuousAt.eventually_const_lt (show (1 : ℝ) / 2 < (1 / (S.L : ℝ) ^ j) ^ (0 : ℝ)
        by norm_num)).filter_mono nhdsWithin_le_nhds] with b hb he
    exact ⟨hb, he⟩
  obtain ⟨β, ⟨hβ, hβ₁⟩, hb⟩ := hnear.exists
  have hle : ρ ≤ 4 * ρ := by linarith
  refine ⟨β, ⟨hβ, hβ₁⟩, fun b h ↦ (hA.A_le b h).trans hle, ?_, ?_, ?_, ?_, ?_⟩
  · exact fun x _ μ ν hx ↦ (hA.grad_le x μ ν hx).trans hle
  · apply holderBoundOn_plaq_one
    intro x y μ ν hx hy hxy
    have h₁ : (1 : ℝ) ≤ d1 x y := by exact_mod_cast hxy
    have h₂ : 1 / 2 ≤ ((d1 x y : ℝ) / S.L ^ j) ^ β :=
      hb.le.trans (Real.rpow_le_rpow (by positivity) (by gcongr) hβ.le)
    simp only [SecondEntryForms.gradForms_K]
    refine (mul_le_mul_of_nonneg_left (norm_sub_le _ _) (sq_nonneg _)).trans ?_
    rw [mul_add]
    exact (add_le_add (hA.grad_le y μ ν hy) (hA.grad_le x μ ν hx)).trans (by nlinarith)
  · intro x _ _
    simpa using (hρ.trans hle)
  · exact HolderBoundOn.zero (by positivity)
  · intro b _ _
    simpa using (hρ.trans hle)

section Interior

variable {n : ℕ} [NeZero n]

/-- Retain the second entry on the interior bonds only (Core `def:smooth-pair`). -/
def PairOn.interiorPart {Q : Finset (Site n)} (q : PairOn N Q) : PairOn N Q :=
  ⟨q.U, fun b ↦ if b.val ∈ innerBondsIn Q then q.J b else 0⟩

theorem PairOn.eqOnInterior_interiorPart {Q : Finset (Site n)} (q : PairOn N Q) :
    q.EqOnInterior q.interiorPart :=
  ⟨rfl, fun _ hb ↦ (ite_eq_left hb).symm⟩

@[simp]
theorem PairOn.interiorPart_trivial {Q : Finset (Site n)} :
    (PairOn.trivial : PairOn N Q).interiorPart = .trivial := by
  simp [interiorPart, trivial]
  rfl

end Interior

variable [NeZero N] {G : GaugeGroup N} [CompactSpace G.carrier] [ConnectedSpace G.carrier]

/-- The radius `ρ₀` of Core `lem:cell-smooth`, "The third order". The two bounds on `A`
and the five on the forms of `J` suffice, uniformly in the scale and the set of sites.
The condition on the configuration follows by applying `prop:space-stability`(ii) with
an auxiliary exponent, then discarding the current of the moved pair. -/
theorem exists_mem_pairSpace_of_isFieldOfSize {L : ℕ} (hL : 28 ≤ L)
    {P₀ : DerivedConstants G.lieInput_of_compactSpace L} (hP₀ : P₀.Good)
    {α₀ α₁ : ℝ} (hα₀ : 0 < α₀) (hα₁ : 0 < α₁) :
    ∃ ρ₀ : ℝ, 0 < ρ₀ ∧ ∀ {C : CubeSystem} (P : PairSpaceParams N C G), C.L = L →
      P.setting.consts.SameNumbers P₀ → ∀ {j : ℕ}, j ≤ C.k → ∀ {X : Finset (Site C.size)}
      {q : PairOn N X} {A : Form1 N C.size}, (∀ b ∈ bondsIn X, A b.1 b.2 ∈ G.lieC) →
      (∀ b, q.U b = expU ((Complex.I * C.spacing 0) • A b.1.1 b.1.2)) →
      IsFieldOfSize C.toScales 1 X j ρ₀ A → (∀ b, q.J b ∈ G.lieC) →
      HasDivergenceSize G C.toScales 1 X j P.βd ρ₀ q.J →
      q ∈ pairSpace P j X α₀ α₁ α₀ := by
  by_cases hR : ∃ R : SeqDom, R.L = L
  case neg => exact ⟨1, one_pos, fun {C} _ e ↦ (hR ⟨C.seqDom, e⟩).elim⟩
  obtain ⟨R, rfl⟩ := hR
  obtain ⟨a, c, ha, -, hc, H⟩ :=
    exists_spaceStability_ii G G.lieInput_of_compactSpace R P₀ hP₀
  have h₀ : 0 < min α₀ a := lt_min hα₀ ha
  have h₁ : 0 < min α₁ a := lt_min hα₁ ha
  set ρ := min α₀ (c * min (min α₀ a) (min α₁ a) / 4)
  have hρ : 0 < ρ := lt_min hα₀ (by positivity)
  refine ⟨ρ, hρ, ?_⟩
  intro C P e hP j hj X q A hA hU hs hJ hsize
  -- Extend the field by zero off X before applying space stability.
  let B := Form1.ofBondsIn X fun b ↦ A b.1.1 b.1.2
  have heq : EqOnBondsIn X B A := fun _ hb ↦ Form1.ofBondsIn_of_mem _ hb
  have hm : ∀ μ x, B μ x ∈ G.lieC := by
    intro μ x
    by_cases hb : (μ, x) ∈ bondsIn X
    · exact (heq _ hb).symm ▸ hA _ hb
    · unfold B
      rw [Form1.ofBondsIn_of_notMem _ hb]
      exact GaugeGroup.lie_subset_lieC G.zero_mem_lie
  have hB : IsFieldOfSize C.toScales 1 X j ρ B := by
    refine ⟨fun b hb ↦ by rw [heq b hb]; exact hs.A_le b hb, ?_⟩
    intro x μ ν hx
    obtain ⟨hx₀, hxμ, hxν, hxμν⟩ := plaqCorners_subset_iff.1 hx
    unfold Dfw
    rw [heq (ν, x) (mem_bondsIn.2 ⟨hx₀, hxν⟩),
      heq (ν, x + unit _ μ) (mem_bondsIn.2 ⟨hxμ, hxμν⟩)]
    exact hs.grad_le x μ ν hx
  obtain ⟨δ, hδ, hshift⟩ := hB.exists_isShiftOfSize_one hρ.le
  let P' : PairSpaceParams N C G :=
    { P with setting := { P.setting with pair :=
        { P.setting.pair with βd := δ, βd_pos := hδ.1, βd_lt_one := hδ.2 } } }
  obtain ⟨A', hr, hd⟩ := H P' e hP (hL.trans_eq e.symm) (X := X)
    h₀.le h₁.le (min_le_right _ _) (min_le_right _ _)
    (show 4 * ρ ≤ c * min (min α₀ a) (min α₁ a) by
      linarith only [show ρ ≤ _ from min_le_right α₀ (c * min (min α₀ a) (min α₁ a) / 4)])
    (U := 1) (A' := 0) (A := B) (ψ := 0)
    { j_le := hj
      rep := isPairSpaceRep_trivial P'.Br_nonneg (by positivity) (by positivity) (by positivity)
      derived := by
        rw [SupportField.toConfig_extend_one_one, PairOn.toConfig_trivial]
        exact P'.setting.derived_one _ _ (by positivity)
      A_mem := hm
      ψ_mem := fun _ ↦ GaugeGroup.lie_subset_lieC G.zero_mem_lie
      shift := by rwa [SupportField.toConfig_extend_one_one] }
  have hu : ((PairOn.trivial : PairOn N X).move (C.spacing 0) P'.setting.hG B 0).U = q.U := by
    funext b
    rw [PairOn.move_U, heq _ b.2, hU]
    exact mul_one _
  refine ⟨1, A', ⟨(hr.toIsPairSpaceConfigRep.congr_U hu).mono P.Br_nonneg
    (min_le_left _ _) (min_le_left _ _), hJ, ?_⟩, ?_⟩
  · rw [SupportField.toConfig_extend_one_one]
    exact hsize.mono_const (min_le_left _ _)
  · rw [← PairOn.toConfig_congr hu]
    exact hd.mono (min_le_left _ _)

omit [NeZero N] in
/-- The transport in the Hölder test is complex linear (Core `eq:local-divergence-size`). -/
theorem HolderBoundOn.smul {n : ℕ} {U : Config N n} {Y T : Finset (Site n)} {s : ℕ}
    {ι : Type*} {cell : ι → Set (Fin 4 → ℤ)} {f : ι → Form0 N n} {c β : ℝ}
    (h : HolderBoundOn U Y T s cell f c β) (z : ℂ) :
    HolderBoundOn U Y T s cell (z • f) (‖z‖ * c) β := by
  intro i x y γ hx hy hγ h₀ hs hX
  simp only [Pi.smul_apply, Ad_smul, ← smul_sub, norm_smul, mul_assoc]
  exact mul_le_mul_of_nonneg_left (h i x y γ hx hy hγ h₀ hs hX) (norm_nonneg _)

/-- The disc used for Cauchy's estimate in Core `lem:cell-smooth`. Along the line through
`(A, J)` with the seven bounds at most `ρ`, the pair belongs to the space for `|z|ρ ≤ ρ₀`. -/
theorem exists_mem_pairSpace_line {L : ℕ} (hL : 28 ≤ L)
    {P₀ : DerivedConstants G.lieInput_of_compactSpace L} (hP₀ : P₀.Good)
    {α₀ α₁ : ℝ} (hα₀ : 0 < α₀) (hα₁ : 0 < α₁) :
    ∃ ρ₀ : ℝ, 0 < ρ₀ ∧ ∀ {C : CubeSystem} (P : PairSpaceParams N C G), C.L = L →
      P.setting.consts.SameNumbers P₀ → ∀ {j : ℕ}, j ≤ C.k → ∀ {Y : Finset (Site C.size)}
      {A : Form1 N C.size} {J : bondsIn Y → Matrix (Fin N) (Fin N) ℂ} {ρ : ℝ},
      (∀ b ∈ bondsIn Y, A b.1 b.2 ∈ G.lieC) → IsFieldOfSize C.toScales 1 Y j ρ A →
      (∀ b, J b ∈ G.lieC) → HasDivergenceSize G C.toScales 1 Y j P.βd ρ J →
      ∀ z : ℂ, ‖z‖ * ρ ≤ ρ₀ →
        (⟨fun b ↦ expU ((Complex.I * C.spacing 0) • (z • A b.1.1 b.1.2)), z • J⟩ : PairOn N Y) ∈
          pairSpace P j Y α₀ α₁ α₀ := by
  obtain ⟨ρ₀, hp, H⟩ := exists_mem_pairSpace_of_isFieldOfSize hL hP₀ hα₀ hα₁
  refine ⟨ρ₀, hp, ?_⟩
  rintro C P e hP j hj Y A J r hA hs hJ ⟨F, hF, hsize⟩ z hz
  have hscale {a : ℝ} {M : Matrix (Fin N) (Fin N) ℂ} (h : a * ‖M‖ ≤ r) :
      a * ‖z • M‖ ≤ ‖z‖ * r := by
    rw [norm_smul, mul_left_comm]
    exact mul_le_mul_of_nonneg_left h (norm_nonneg _)
  refine H P e hP hj (A := z • A)
    (fun b hb ↦ (G.lieCSubmodule P.setting.hG).smul_mem z (hA b hb)) (fun _ ↦ rfl)
    ⟨fun b hb ↦ (hscale (hs.A_le b hb)).trans hz, ?_⟩
    (fun b ↦ (G.lieCSubmodule P.setting.hG).smul_mem z (hJ b)) ?_
  · intro x μ ν hx
    rw [Pi.smul_apply, ← DfwLinearMap_apply, map_smul, Pi.smul_apply]
    exact (hscale (hs.grad_le x μ ν hx)).trans hz
  · refine HasDivergenceSize.mono_const ⟨z • F, hF.smul P.setting.hG z, ?_⟩ hz
    refine ⟨fun x hx μ ν hy ↦ hscale (hsize.K_le x hx μ ν hy), ?_,
      fun x hx hy ↦ hscale (hsize.ψ_le x hx hy), ?_,
      fun b hb ht ↦ hscale (hsize.p_le b hb ht)⟩
    · rw [mul_div_assoc]
      exact hsize.K_holder.smul z
    · rw [mul_div_assoc]
      exact hsize.ψ_holder.smul z

namespace IsSmoothPairRep

variable {βd h t β' : ℝ} {q : PairOn N X} {u : Site S.size → G.carrier}
  {A : Form1 N S.size} {F : SecondEntryForms N S.size}

omit [NeZero N] [CompactSpace G.carrier] [ConnectedSpace G.carrier] in
/-- The identity pair with the zero forms meets (S1)–(S4) of Core `def:smooth-pair`. -/
theorem trivial (G : GaugeGroup N) (hh : 0 ≤ h) (ht : 0 ≤ t) :
    IsSmoothPairRep (S := S) (Q := X) (G := G) j βd h t β' .trivial 1 0 0 := by
  have e : (fun x : Site S.size ↦ ((1 : Site S.size → G.carrier) x :
      (Matrix (Fin N) (Fin N) ℂ)ˣ)) = 1 := rfl
  refine
    { A_mem := fun _ _ ↦ GaugeGroup.lie_subset_lieC G.zero_mem_lie
      U_eq := fun b ↦ by rw [e, PairOn.gauge_one]; simp [PairOn.trivial]
      isFormOf := by rw [e, PairOn.gauge_one]; exact SecondEntryForms.isFormOf_zero _ _ _ _
      norm_A_le := fun _ _ ↦ by simpa using by positivity
      norm_grad_le := fun _ _ _ _ ↦ by simpa [Dfw, Ad] using by positivity
      norm_grad_sub_le := fun _ _ _ _ _ _ ↦ by simpa [Dfw, Ad] using by positivity
      norm_K_add_norm_ψ_le := fun _ _ _ _ _ _ ↦ by simpa using by positivity
      norm_ψ_le := fun _ _ ↦ by simpa using by positivity
      norm_K_sub_add_norm_ψ_sub_le := fun _ _ _ _ _ _ ↦ by simpa using by positivity
      norm_ψ_sub_le := fun _ _ _ _ ↦ by simpa using by positivity
      norm_p_le := fun _ _ ↦ by simpa using by positivity }

omit [NeZero N] [CompactSpace G.carrier] [ConnectedSpace G.carrier] in
/-- The second entry, completed by zero, takes values in the complexified Lie algebra
(Core `def:smooth-pair` and `eq:divergence-form`). -/
theorem interiorPart_J_mem (H : IsSmoothPairRep j βd h t β' q u A F) (hG : G.LieInput)
    (b : bondsIn X) : (q.gauge fun x ↦ u x).interiorPart.J b ∈ G.lieC := by
  by_cases hb : b.val ∈ innerBondsIn X
  · rw [← (q.gauge fun x ↦ u x).eqOnInterior_interiorPart.2 b hb, H.isFormOf.eq _ hb]
    obtain ⟨hx, hy⟩ := mem_bondsIn.1 b.property
    exact (G.lieCSubmodule hG).add_mem ((G.lieCSubmodule hG).add_mem
      (SecondEntryForms.Ds2_mem_of_mem_innerBondsIn hG (fun _ _ ↦ G.complexified.one_mem)
        H.isFormOf.K_mem hb)
      ((G.lieCSubmodule hG).smul_mem _ ((G.lieCSubmodule hG).sub_mem
        (GaugeGroup.Ad_mem_lieC hG G.complexified.one_mem (H.isFormOf.ψ_mem _ hy))
        (H.isFormOf.ψ_mem _ hx)))) (H.isFormOf.p_mem _ hb)
  · simpa [PairOn.interiorPart, hb] using GaugeGroup.lie_subset_lieC G.zero_mem_lie

omit [NeZero N] [CompactSpace G.carrier] [ConnectedSpace G.carrier] in
/-- (S3) and (S4) give all five bounds of `eq:local-divergence-size` with the
original exponent `β_d`, also on the faces of `Q_*` (Core `lem:cell-smooth`). -/
theorem hasDivergenceSize (H : IsSmoothPairRep j βd h t β' q u A F)
    (hh : h ∈ Set.Icc (0 : ℝ) 1) (ht : 0 ≤ t) (hβ : 0 ≤ βd) :
    HasDivergenceSize G S 1 X j βd (2 * h ^ 2 * t)
      (q.gauge fun x ↦ u x).interiorPart.J := by
  have hp := hh.1
  have h₂ : h ^ 2 * t ≤ 2 * h ^ 2 * t := by nlinarith [mul_nonneg (sq_nonneg h) ht]
  have hβ₂ : 2 * h ^ (2 + βd) * t ≤ 2 * h ^ 2 * t := by
    rw [Real.rpow_add_of_nonneg hp (by norm_num) hβ, Real.rpow_two]
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
      (mul_le_of_le_one_right (sq_nonneg h) (Real.rpow_le_one hp hh.2 hβ)) (by norm_num)) ht
  refine ⟨F, H.isFormOf.congr_interior (PairOn.eqOnInterior_interiorPart _).2, ?_⟩
  refine ⟨?_, ?_, fun x hx _ ↦ (H.norm_ψ_le x hx).trans h₂, ?_, ?_⟩
  · exact fun x hx μ ν hy ↦ (le_add_of_nonneg_right (by positivity)).trans
      ((H.norm_K_add_norm_ψ_le x μ ν hy x hx).trans h₂)
  · apply holderBoundOn_plaq_one
    intro x y μ ν hx hy _
    exact (le_add_of_nonneg_right (by positivity)).trans
      ((H.norm_K_sub_add_norm_ψ_sub_le x y μ ν hx hy).trans
        (mul_le_mul_of_nonneg_right hβ₂ (by positivity)))
  · intro _ x y γ hx hy _ _ _ _
    rw [div_mul_eq_mul_div, le_div_iff₀' (sq_pos_of_pos (S.spacing_pos j))]
    simpa [Ad] using (H.norm_ψ_sub_le x hx y hy).trans
      (mul_le_mul_of_nonneg_right hβ₂ (by positivity))
  · intro b hb _
    exact (H.norm_p_le b hb).trans ((mul_le_mul_of_nonneg_right
      (pow_le_pow_of_le_one hp hh.2 (show 2 ≤ 3 by omega)) ht).trans h₂)

end IsSmoothPairRep

/-- The domain assertion of Core `lem:cell-smooth`, uniformly in the pair and both
exponents. It holds on the whole box, so `PairOn.restrict_mem_pairSpace` applies to
every domain inside. -/
theorem exists_mem_pairSpace_of_isSmoothPairRep {L : ℕ} (hL : 28 ≤ L)
    {P₀ : DerivedConstants G.lieInput_of_compactSpace L} (hP₀ : P₀.Good)
    {α₀ α₁ : ℝ} (hα₀ : 0 < α₀) (hα₁ : 0 < α₁) :
    ∃ d : ℝ, 0 < d ∧ ∀ {C : CubeSystem} (P : PairSpaceParams N C G), C.L = L →
      P.setting.consts.SameNumbers P₀ → ∀ {j : ℕ}, j ≤ C.k → ∀ {X : Finset (Site C.size)}
      {h t β' : ℝ} {q : PairOn N X} {u : Site C.size → G.carrier}
      {A : Form1 N C.size} {F : SecondEntryForms N C.size},
      h ∈ Set.Icc (0 : ℝ) 1 → 0 ≤ t → t ≤ d → IsSmoothPairRep j P.βd h t β' q u A F →
      (q.gauge fun x ↦ u x).interiorPart ∈ pairSpace P j X α₀ α₁ α₀ := by
  obtain ⟨ρ, hρ, H⟩ := exists_mem_pairSpace_of_isFieldOfSize hL hP₀ hα₀ hα₁
  refine ⟨ρ / 2, half_pos hρ, ?_⟩
  intro C P e hP j hj X h t β' q u A F hh ht htd hq
  have h₂ := mul_le_of_le_one_left ht (pow_le_one₀ hh.1 hh.2 (n := 2))
  refine H P e hP hj hq.A_mem hq.U_eq ⟨?_, ?_⟩ (hq.interiorPart_J_mem P.setting.hG) ?_
  · exact fun b hb ↦ (hq.norm_A_le b hb).trans
      ((mul_le_of_le_one_left ht hh.2).trans (by linarith))
  · exact fun x μ ν hx ↦ (hq.norm_grad_le x μ ν hx).trans (by linarith)
  · exact (hq.hasDivergenceSize hh ht P.βd_pos.le).mono_const (by linarith)

end CoreLean.WilsonLoop
