module

public import CoreLean.LP4a
public import CoreLean.LR3
public import CoreLean.LR4

@[expose] public section

/-! # `lem:restriction`, LR5: the statement

`lem:restriction`: let `j ≤ j' ≤ k`, `X ⊂ Y` with `Y` a union of cubes of `π_{j'}`, and `(𝐔, 𝐉)` a pair on the bonds of
`Y` which satisfies the conditions (i)–(iii) of `def:pair-space` for the scale `j'` and the domain `Y` with the constants
`(α₀, α₁, γ₀)` and a real part `U` (`PairConditions`). Its restriction to the bonds of `X` (`restrictPairTo`) satisfies
these conditions for the scale `j` and the domain `X`, with the real part `U|_X` (`restrictRealTo`) and the form `A'|_X`
(`restrictFormTo`), with the same constants if `j' = j` (`restriction_same`) and with `(3λα₀, λα₁, λ²γ₀)`,
`λ = a_j/a_{j'}`, if `j' > j` (`restriction_finer`). The condition (iv) passes to the restriction with the constant
`λα₀` (`DerivedBounds.scale`, `DerivedBounds.anti_congr`; `restriction_derived`). Consequently, for `j' > j`, the
restriction of a pair of `𝔘^c_{j'}(Y; α₀, α₁)` belongs to `𝔘^c_j(X; 3λα₀, λα₁)` (`restriction_pairSpace₂`).
The hypothesis `X ∈ 𝐃_j` of the core is not used. `X ⊂ Y` and `Y` a union of cubes of `π_{j'}` are.
* `PairConditions`, `PairSpaceRep.conditions`, `PairConditions.toRep`, `isOfSize_mono`, `restrictPairTo`,
  `restrictRealTo`, `restrictFormTo`, `restriction_core`, `restriction_same`, `restriction_finer`,
  `DerivedBounds.scale`, `restriction_derived`, `restriction_pairSpace₂`. -/

open Set
open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean
namespace RetainedSmallField

open Lattices SeqDom SequenceAverages SequenceOperators RetainedGauge RetainedVariational PairConcrete LatticePaths

variable {N : ℕ} [NeZero N] {G : GaugeGroup N}
local notation "Mat" => Matrix (Fin N) (Fin N) ℂ

variable {S : SeqDom} {hG : G.LieInput}

/-- **The conditions (i)–(iii) of `def:pair-space`** for a pair with the representative `𝐔 = e^{ia₀A'}U` (the fields
of `PairSpaceRep` without (iv)). -/
structure PairConditions (Q : PairSetting hG S) (j : ℕ) (X : Set (Tor (ellT S.L S.mT))) (α₀ α₁ γ₀ : ℝ)
    (q : PairOn (N := N) S X) (U : SupportedConfig S (fineSet S X) N) (A' : XBonds S X → Mat) : Prop where
  second_mem : ∀ b, q.2 b ∈ G.lieC
  rep : ∀ b, q.1 b = expU ((Complex.I * aC S) • A' b) * U b
  real_mem : ∀ b, U b ∈ G.carrier
  real_plaq : ∀ μ ν x, μ ≠ ν → PlaqIn (fineSet S X) μ ν x →
    hs ((plaq (supportedConfigValue S (fineSet S X) U) μ ν x : Mat) - 1) ≤ α₀ * (a0 S / sp S.L S.k j) ^ 2
  real_boxes : ∀ B : CoverGridBox, PairBox S X j B →
    BoxGauge (G := G) S (supportedConfigValue S (fineSet S X) U) j B (boxSide S j B / sp S.L S.k j * Q.Br * α₀)
  form_mem : ∀ b, A' b ∈ G.lieC
  form_sup : sp S.L S.k j * sup1On S X (formValue S X A') ≤ α₁
  form_grad : sp S.L S.k j ^ 2 * supGradOn S X (supportedConfigValue S (fineSet S X) U) (formValue S X A') ≤ α₁
  plaq_bound : ∀ μ ν x, μ ≠ ν → PlaqIn (fineSet S X) μ ν x →
    hs ((plaq (pairConfig S q) μ ν x : Mat) - 1) ≤ α₀ * (a0 S / sp S.L S.k j) ^ 2
  second_size : IsOfSize S hG Q.βd X (supportedConfigValue S (fineSet S X) U) j γ₀ (formValue S X q.2)

variable {Q : PairSetting hG S} {j : ℕ} {X : Set (Tor (ellT S.L S.mT))} {α₀ α₁ γ₀ : ℝ}
  {q : PairOn (N := N) S X} {U : SupportedConfig S (fineSet S X) N}

theorem PairSpaceRep.conditions {A' : XBonds S X → Mat} (h : PairSpaceRep Q j X α₀ α₁ γ₀ q U A') : PairConditions Q j X α₀ α₁ γ₀ q U A' :=
  ⟨h.second_mem, h.rep, h.real_mem, h.real_plaq, h.real_boxes, h.form_mem, h.form_sup, h.form_grad, h.plaq_bound,
    h.second_size⟩

theorem PairConditions.toRep {A' : XBonds S X → Mat} (h : PairConditions Q j X α₀ α₁ γ₀ q U A')
    (hD : DerivedBounds S Q.P Q.mc Q.mc_le Q.m₁_le j X α₀ (supportedConfigValue S (fineSet S X) U) (pairConfig S q)) :
    PairSpaceRep Q j X α₀ α₁ γ₀ q U A' :=
  ⟨h.second_mem, h.rep, h.real_mem, h.real_plaq, h.real_boxes, h.form_mem, h.form_sup, h.form_grad, h.plaq_bound,
    h.second_size, hD⟩

omit [NeZero N] in
theorem isOfSize_mono {βd : ℝ} {V : Config N (SequenceAverages.N0 S)} {J : Form1 N (SequenceAverages.N0 S)}
    {γ γ' : ℝ} (h : IsOfSize S hG βd X V j γ J) (hγ : γ ≤ γ') : IsOfSize S hG βd X V j γ' J := by
  obtain ⟨h0, K, ψ, p, hD⟩ := h
  exact ⟨h0.trans hγ, K, ψ, p, ⟨hD.K_mem, hD.ψ_mem, hD.p_mem, hD.eq, hD.K_sup.trans hγ, hD.K_holder.trans hγ,
    hD.ψ_sup.trans hγ, hD.ψ_holder.trans hγ, hD.p_sup.trans hγ, hD.K_skew⟩⟩

variable (S)

/-- The restriction of a pair on the bonds of `Y` to the bonds of `X`. -/
def restrictPairTo (Y X : Set (Tor (ellT S.L S.mT))) (q : PairOn (N := N) S Y) : PairOn (N := N) S X :=
  restrictPair S X (pairConfig S q) (formValue S Y q.2)

/-- The restriction `U|_X` of a real part on the bonds of `Y`. -/
def restrictRealTo (Y X : Set (Tor (ellT S.L S.mT))) (U : SupportedConfig S (fineSet S Y) N) :
    SupportedConfig S (fineSet S X) N :=
  restrictSupport S (fineSet S X) (supportedConfigValue S (fineSet S Y) U)

/-- The restriction `A'|_X` of a form on the bonds of `Y`. -/
def restrictFormTo (Y X : Set (Tor (ellT S.L S.mT))) (A' : XBonds S Y → Mat) : XBonds S X → Mat :=
  restrictForm S X (formValue S Y A')

omit [NeZero N] in
theorem bond_mem_of_subset {X Y : Set (Tor (ellT S.L S.mT))} (hXY : X ⊆ Y) (b : XBonds S X) :
    b.val ∈ supportBondSet S (fineSet S Y) :=
  ⟨preimage_mono hXY b.prop.1, preimage_mono hXY b.prop.2⟩

omit [NeZero N] in
theorem formValue_on {Y : Set (Tor (ellT S.L S.mT))} (J : XBonds S Y → Mat) {μ : Fin 4}
    {x : Site (SequenceAverages.N0 S)} (h : (μ, x) ∈ supportBondSet S (fineSet S Y)) :
    formValue S Y J μ x = J ⟨(μ, x), h⟩ := dif_pos h

omit [NeZero N] in
theorem configValue_on {W : Set (Site (SequenceAverages.N0 S))} (V : SupportedConfig S W N) {μ : Fin 4}
    {x : Site (SequenceAverages.N0 S)} (h : (μ, x) ∈ supportBondSet S W) :
    supportedConfigValue S W V μ x = V ⟨(μ, x), h⟩ := dif_pos h

omit [NeZero N] in
/-- `α(a₀/a_{j'})² ≤ α'(a₀/a_j)²` from `(a_j/a_{j'})²α ≤ α'`. -/
theorem plaq_unit_le {j j' : ℕ} {α α' : ℝ} (h : (sp S.L S.k j / sp S.L S.k j') ^ 2 * α ≤ α') :
    α * (a0 S / sp S.L S.k j') ^ 2 ≤ α' * (a0 S / sp S.L S.k j) ^ 2 := by
  have hsj := Lattices.sp_pos (k := S.k) S.Lpos j
  have hsj' := Lattices.sp_pos (k := S.k) S.Lpos j'
  have e : α * (a0 S / sp S.L S.k j') ^ 2 = (sp S.L S.k j / sp S.L S.k j') ^ 2 * α * (a0 S / sp S.L S.k j) ^ 2 := by
    field_simp
  rw [e]
  exact mul_le_mul_of_nonneg_right h (by positivity)

/-- **The conditions (i)–(iii) of the restriction**, with constants dominating `(λ²α₀, λα₁, λ²γ₀)` and given gauges
on the boxes of `X`. -/
theorem restriction_core {Y : Set (Tor (ellT S.L S.mT))} (hXY : X ⊆ Y) {j' : ℕ} (hjj : j ≤ j') (hj'k : j' ≤ S.k)
    {q : PairOn (N := N) S Y} {U : SupportedConfig S (fineSet S Y) N} {A' : XBonds S Y → Mat}
    (hq : PairConditions Q j' Y α₀ α₁ γ₀ q U A') {α₀X α₁X γ₀X : ℝ}
    (hα : (sp S.L S.k j / sp S.L S.k j') ^ 2 * α₀ ≤ α₀X) (hα₁ : sp S.L S.k j / sp S.L S.k j' * α₁ ≤ α₁X)
    (hγ : (sp S.L S.k j / sp S.L S.k j') ^ 2 * γ₀ ≤ γ₀X)
    (hbox : ∀ B, PairBox S X j B → BoxGauge (G := G) S (supportedConfigValue S (fineSet S X)
      (restrictRealTo S Y X U)) j B (boxSide S j B / sp S.L S.k j * Q.Br * α₀X)) :
    PairConditions Q j X α₀X α₁X γ₀X (restrictPairTo S Y X q) (restrictRealTo S Y X U) (restrictFormTo S Y X A') := by
  have hf : fineSet S X ⊆ fineSet S Y := preimage_mono hXY
  have hsj := Lattices.sp_pos (k := S.k) S.Lpos j
  have hsj' := Lattices.sp_pos (k := S.k) S.Lpos j'
  have hlam1 : sp S.L S.k j / sp S.L S.k j' ≤ 1 := by
    rw [div_le_one hsj']
    unfold sp; gcongr
    all_goals first | exact hjj | exact (eta_pos S.Lpos).le | exact_mod_cast S.Lpos
  have hlam0 : 0 ≤ sp S.L S.k j / sp S.L S.k j' := (div_pos hsj hsj').le
  have hα₁0 : 0 ≤ α₁ := le_trans (mul_nonneg hsj'.le (supOn_nonneg fun _ => norm_nonneg _)) hq.form_sup
  -- the values of the restriction
  have hU : ∀ μ x, x ∈ bondsOf (fineSet S X) μ → supportedConfigValue S (fineSet S X) (restrictRealTo S Y X U) μ x =
      supportedConfigValue S (fineSet S Y) U μ x := fun μ x hx => support_config_value_on S _ _ μ x hx
  have hA : ∀ μ x, x ∈ bondsOf (fineSet S X) μ → formValue S X (restrictFormTo S Y X A') μ x =
      formValue S Y A' μ x := fun μ x hx => formValue_on S _ (μ := μ) (x := x) hx
  have hJ : ∀ μ x, x ∈ bondsOf (fineSet S X) μ → formValue S X (restrictPairTo S Y X q).2 μ x =
      formValue S Y q.2 μ x := fun μ x hx => formValue_on S _ (μ := μ) (x := x) hx
  refine
    { second_mem := fun b => ?_
      rep := fun b => ?_
      real_mem := fun b => ?_
      real_plaq := fun μ ν x hne hP => ?_
      real_boxes := hbox
      form_mem := fun b => ?_
      form_sup := ?_
      form_grad := ?_
      plaq_bound := fun μ ν x hne hP => ?_
      second_size := ?_ }
  · show formValue S Y q.2 b.val.1 b.val.2 ∈ G.lieC
    rw [formValue_on S q.2 (bond_mem_of_subset S hXY b)]
    exact hq.second_mem _
  · show supportedConfigValue S (fineSet S Y) q.1 b.val.1 b.val.2 = expU ((Complex.I * aC S) • formValue S Y A' b.val.1 b.val.2) *
      supportedConfigValue S (fineSet S Y) U b.val.1 b.val.2
    rw [configValue_on S q.1 (bond_mem_of_subset S hXY b), formValue_on S A' (bond_mem_of_subset S hXY b),
      configValue_on S U (bond_mem_of_subset S hXY b)]
    exact hq.rep _
  · show supportedConfigValue S (fineSet S Y) U b.val.1 b.val.2 ∈ G.carrier
    rw [configValue_on S U (bond_mem_of_subset S hXY b)]
    exact hq.real_mem _
  · rw [restrictRealTo, plaq_restrict_eq (S := S) (X := X) _ hP]
    exact (hq.real_plaq μ ν x hne (plaqIn_mono S hf hP)).trans (plaq_unit_le S hα)
  · show formValue S Y A' b.val.1 b.val.2 ∈ G.lieC
    rw [formValue_on S A' (bond_mem_of_subset S hXY b)]
    exact hq.form_mem _
  · have h1 := scaled_le 1 hsj hsj' (supOn_nonneg fun _ => norm_nonneg _) (sup1On_restrict S hXY hA)
      (by simpa using hq.form_sup)
    simp only [pow_one] at h1
    exact h1.trans (by nlinarith)
  · have h2 := scaled_le 2 hsj hsj' (supOn_nonneg fun _ => norm_nonneg _) (supGradOn_restrict S hXY hU hA)
      hq.form_grad
    refine h2.trans ?_
    have : (sp S.L S.k j / sp S.L S.k j') ^ 2 ≤ sp S.L S.k j / sp S.L S.k j' := by nlinarith
    nlinarith
  · show hs ((plaq (supportedConfigValue S (fineSet S X) (restrictSupport S (fineSet S X) (pairConfig S q))) μ ν x :
      Mat) - 1) ≤ _
    rw [plaq_restrict_eq (S := S) (X := X) _ hP]
    exact (hq.plaq_bound μ ν x hne (plaqIn_mono S hf hP)).trans (plaq_unit_le S hα)
  · exact isOfSize_mono (isOfSize_restrict S hG Q.βd_pos.le hXY hjj hj'k hU hJ hq.second_size) hγ

/-- **`lem:restriction` at the same scale.** -/
theorem restriction_same {Y : Set (Tor (ellT S.L S.mT))} (hXY : X ⊆ Y) (hjk : j ≤ S.k)
    {q : PairOn (N := N) S Y} {U : SupportedConfig S (fineSet S Y) N} {A' : XBonds S Y → Mat}
    (hq : PairConditions Q j Y α₀ α₁ γ₀ q U A') :
    PairConditions Q j X α₀ α₁ γ₀ (restrictPairTo S Y X q) (restrictRealTo S Y X U) (restrictFormTo S Y X A') := by
  have hsj := Lattices.sp_pos (k := S.k) S.Lpos j
  have e : sp S.L S.k j / sp S.L S.k j = 1 := div_self hsj.ne'
  refine restriction_core S hXY le_rfl hjk hq (by rw [e]; simp) (by rw [e]; simp) (by rw [e]; simp) ?_
  exact box_gauge_same S hXY (fun μ x hx => support_config_value_on S _ _ μ x hx) hq.real_boxes

/-- **`lem:restriction` at a finer scale**, with the constants `eq:restriction`. -/
theorem restriction_finer {Y : Set (Tor (ellT S.L S.mT))} (hXY : X ⊆ Y) {j' : ℕ} (hjj : j < j') (hj'k : j' ≤ S.k)
    (hY : IsCubeUnion S (gridSide S (S.L ^ S.mM) j') Y) (hα₀ : 0 ≤ α₀)
    {q : PairOn (N := N) S Y} {U : SupportedConfig S (fineSet S Y) N} {A' : XBonds S Y → Mat}
    (hq : PairConditions Q j' Y α₀ α₁ γ₀ q U A') :
    PairConditions Q j X (3 * (sp S.L S.k j / sp S.L S.k j') * α₀) (sp S.L S.k j / sp S.L S.k j' * α₁)
      ((sp S.L S.k j / sp S.L S.k j') ^ 2 * γ₀)
      (restrictPairTo S Y X q) (restrictRealTo S Y X U) (restrictFormTo S Y X A') := by
  have hsj := Lattices.sp_pos (k := S.k) S.Lpos j
  have hsj' := Lattices.sp_pos (k := S.k) S.Lpos j'
  have hlam1 : sp S.L S.k j / sp S.L S.k j' ≤ 1 := by
    rw [div_le_one hsj']
    unfold sp; gcongr
    all_goals first | omega | exact (eta_pos S.Lpos).le | exact_mod_cast S.Lpos
  have hlam0 : 0 ≤ sp S.L S.k j / sp S.L S.k j' := (div_pos hsj hsj').le
  refine restriction_core S hXY hjj.le hj'k hq ?_ le_rfl le_rfl ?_
  · have : (sp S.L S.k j / sp S.L S.k j') ^ 2 ≤ 3 * (sp S.L S.k j / sp S.L S.k j') := by nlinarith
    nlinarith
  · exact box_gauge_finer S hXY hjj hj'k hY (mul_nonneg (by linarith [Q.one_le_Br]) hα₀)
      (fun μ x hx => support_config_value_on S _ _ μ x hx) hq.real_boxes

/-- **The condition (iv) at a finer scale**, with the constant `λα₀`. -/
theorem DerivedBounds.scale {P : DerivedConstants hG S.L} {mc : ℕ} {hmc : mc ≤ S.mT} {hm : P.m₁ ≤ mc} {j' : ℕ}
    (hjj : j ≤ j') {V W : Config N (SequenceAverages.N0 S)} (h : DerivedBounds S P mc hmc hm j' X α₀ V W) :
    DerivedBounds S P mc hmc hm j X (sp S.L S.k j / sp S.L S.k j' * α₀) V W := by
  have hsj := Lattices.sp_pos (k := S.k) S.Lpos j
  have hsj' := Lattices.sp_pos (k := S.k) S.Lpos j'
  intro m hm1 hmj hmk Z hZ hZc
  obtain ⟨h₁, h₂, h₃⟩ := h m hm1 (hmj.trans hjj) hmk Z hZ hZc
  refine ⟨h₁, h₂, fun W' hW' => ⟨fun μ ν x hμν hx => ((h₃ W' hW').1 μ ν x hμν hx).trans_eq ?_,
    fun μ x hx => ((h₃ W' hW').2 μ x hx).trans_eq ?_⟩⟩
  · field_simp
  · field_simp

/-- **The condition (iv) of the restriction.** -/
theorem restriction_derived {Y : Set (Tor (ellT S.L S.mT))} (hXY : X ⊆ Y) {j' : ℕ} (hjj : j ≤ j')
    {q : PairOn (N := N) S Y} {U : SupportedConfig S (fineSet S Y) N}
    (hD : DerivedBounds S Q.P Q.mc Q.mc_le Q.m₁_le j' Y α₀ (supportedConfigValue S (fineSet S Y) U) (pairConfig S q)) :
    DerivedBounds S Q.P Q.mc Q.mc_le Q.m₁_le j X (sp S.L S.k j / sp S.L S.k j' * α₀)
      (supportedConfigValue S (fineSet S X) (restrictRealTo S Y X U)) (pairConfig S (restrictPairTo S Y X q)) :=
  DerivedBounds.anti_congr hXY (fun μ x hx => (support_config_value_on S _ _ μ x hx).symm)
    (fun μ x hx => (support_config_value_on S _ _ μ x hx).symm) (DerivedBounds.scale S hjj hD)

/-- **The restriction of a pair of `𝔘^c_{j'}(Y; α₀, α₁)` belongs to `𝔘^c_j(X; 3λα₀, λα₁)`.** -/
theorem restriction_pairSpace₂ {Y : Set (Tor (ellT S.L S.mT))} (hXY : X ⊆ Y) {j' : ℕ} (hjj : j < j')
    (hj'k : j' ≤ S.k) (hY : IsCubeUnion S (gridSide S (S.L ^ S.mM) j') Y) (hα₀ : 0 ≤ α₀)
    {q : PairOn (N := N) S Y} (hq : q ∈ pairSpace₂ Q j' Y α₀ α₁) :
    restrictPairTo S Y X q ∈
      pairSpace₂ Q j X (3 * (sp S.L S.k j / sp S.L S.k j') * α₀) (sp S.L S.k j / sp S.L S.k j' * α₁) := by
  obtain ⟨U, A', hR⟩ := hq
  have hsj := Lattices.sp_pos (k := S.k) S.Lpos j
  have hsj' := Lattices.sp_pos (k := S.k) S.Lpos j'
  have hlam1 : sp S.L S.k j / sp S.L S.k j' ≤ 1 := by
    rw [div_le_one hsj']
    unfold sp; gcongr
    all_goals first | omega | exact (eta_pos S.Lpos).le | exact_mod_cast S.Lpos
  have hlam0 : 0 ≤ sp S.L S.k j / sp S.L S.k j' := (div_pos hsj hsj').le
  have hC := restriction_finer S hXY hjj hj'k hY hα₀ hR.conditions
  have hD := restriction_derived S hXY hjj.le hR.derived
  refine ⟨restrictRealTo S Y X U, restrictFormTo S Y X A', ?_⟩
  refine PairConditions.toRep ⟨hC.second_mem, hC.rep, hC.real_mem, hC.real_plaq, hC.real_boxes, hC.form_mem,
    hC.form_sup, hC.form_grad, hC.plaq_bound, isOfSize_mono hC.second_size ?_⟩ (hD.mono ?_)
  · have : (sp S.L S.k j / sp S.L S.k j') ^ 2 ≤ 3 * (sp S.L S.k j / sp S.L S.k j') := by nlinarith
    nlinarith
  · nlinarith

end RetainedSmallField
end CoreLean

end
