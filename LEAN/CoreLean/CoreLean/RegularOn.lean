module

public import CoreLean.RegularLayers
public import CoreLean.RetainedPairGeometry
public import CoreLean.RetainedVariationalSupportedGeometry

@[expose] public section

/-! # Regular configurations on the support of a step

BALABAN_CORE.tex, "The support of the step": the configurations of a step have values in `G` and satisfy the bounds
`eq:plaquette-regular` on a support `W`. The support contains the points within `Ma₁` of `Ω₁` (`SupportNear`), so it is a
collar of `Ω₁` in the sense of `SupportCollar`.
* `RegularOn`: values in `G`, and the bounds `RetainedBaseFieldBounds` on `W`; `regularOn_univ`: a field which is regular
  on the torus is regular on the support `𝕋`.
* `retainedBaseFieldBounds_subset`, `RegularOn.subset`: the bounds restrict to subsets.
* `SupportCollar.plaqIn`, `SupportCollar.interior`: the plaquettes at the sites of the layers `j ≥ 1`, and the bonds of
  these layers with their six plaquettes, lie in the support.
* `current_eq_of_interior`, `plaq_congr_in`, `retainedBaseFieldBounds_congr`, `criticalField_congr`: currents, plaquettes,
  the bounds, and criticality read a configuration on the bonds of the support only. -/

open Set
open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean.RetainedSmallField

open Lattices SeqDom SequenceAverages PairConcrete WalkLocal RetainedGauge RetainedVariational SequenceOperators
  LatticePaths

variable {N : ℕ} {G : GaugeGroup N} {S : SeqDom}

/-- **A configuration which is regular on the support `W`**: its values lie in `G`, and it satisfies the bounds
`eq:plaquette-regular` with `α` on `W`. -/
def RegularOn (S : SeqDom) (hG : G.LieInput) (W : Set (Site (SequenceAverages.N0 S)))
    (U : Config N (SequenceAverages.N0 S)) (α : ℝ) : Prop :=
  LatticeKappa.IsGField G U ∧ RetainedBaseFieldBounds (S := S) hG W U α

/-- **The support contains the points within `Ma₁` of `Ω₁`.** -/
def SupportNear (S : SeqDom) (W : Set (Site (SequenceAverages.N0 S))) : Prop :=
  ∀ x, ∀ v ∈ S.Ω 1, dist (S.ef x) v ≤ gridSide S (S.L ^ S.mM) 1 → x ∈ W

/-- Such a support is a collar of `Ω₁`, when `3 ≤ M`. -/
theorem SupportNear.collar {W : Set (Site (SequenceAverages.N0 S))} (hW : SupportNear S W) (hM : 3 ≤ S.L ^ S.mM) :
    SupportCollar S W :=
  supportCollar_of_three fun x y hy h =>
    hW x y hy (h.trans (mul_le_mul_of_nonneg_right (by exact_mod_cast hM) (Lattices.sp_pos S.Lpos 1).le))

/-- A field which is regular on the torus is regular on the support `𝕋`. -/
theorem regularOn_univ {hG : G.LieInput} {U : Config N (SequenceAverages.N0 S)} {α : ℝ} (hα : 0 ≤ α)
    (hU : RegularField S hG U α) : RegularOn S hG Set.univ U α :=
  ⟨hU.1, regularField_baseBounds S U hα hU⟩

/-- **The bounds `eq:base-field-bounds` restrict to subsets.** -/
theorem retainedBaseFieldBounds_subset {hG : G.LieInput}
    {Z Z' : Set (Site (SequenceAverages.N0 S))} (hZ : Z' ⊆ Z) {U : Config N (SequenceAverages.N0 S)} {α : ℝ}
    (h : RetainedBaseFieldBounds (S := S) hG Z U α) : RetainedBaseFieldBounds (S := S) hG Z' U α := fun j hj => by
  obtain ⟨h1, h2⟩ := h j hj
  have hZj : Z' ∩ S.toDomSeq.Ω j ⊆ Z ∩ S.toDomSeq.Ω j := inter_subset_inter_left _ hZ
  have hmono : ∀ {A B : Set (Site (SequenceAverages.N0 S))}, A ⊆ B → ∀ {μ ν x}, PlaqIn A μ ν x → PlaqIn B μ ν x :=
    fun hAB _ _ _ hP => ⟨hAB hP.1, hAB hP.2.1, hAB hP.2.2.1, hAB hP.2.2.2⟩
  exact ⟨fun μ ν x hP => h1 μ ν x (hmono hZj hP), fun μ x hx hx' h6 =>
    h2 μ x (hZj hx) (hZj hx') fun ν hν => ⟨hmono hZ (h6 ν hν).1, hmono hZ (h6 ν hν).2⟩⟩

/-- A field which is regular on `W` is regular on the subsets of `W`. -/
theorem RegularOn.subset {hG : G.LieInput} {W W' : Set (Site (SequenceAverages.N0 S))} (hW : W' ⊆ W)
    {U : Config N (SequenceAverages.N0 S)} {α : ℝ} (h : RegularOn S hG W U α) : RegularOn S hG W' U α :=
  ⟨h.1, retainedBaseFieldBounds_subset hW h.2⟩

/-- The bounds with `α` give those with `α' ≥ α`. -/
theorem RegularOn.mono {hG : G.LieInput} {W : Set (Site (SequenceAverages.N0 S))}
    {U : Config N (SequenceAverages.N0 S)} {α α' : ℝ} (h : RegularOn S hG W U α) (hα : α ≤ α') :
    RegularOn S hG W U α' := by
  refine ⟨h.1, fun j hj => ?_⟩
  obtain ⟨h1, h2⟩ := h.2 j hj
  exact ⟨fun μ ν x hP => (h1 μ ν x hP).trans (mul_le_mul_of_nonneg_right hα (sq_nonneg _)),
    fun μ x hx hx' h6 => (h2 μ x hx hx' h6).trans
      (div_le_div_of_nonneg_right hα (pow_nonneg (Lattices.sp_pos S.Lpos j).le 3))⟩

/-- The sites within `2a₀` of a layer `Ω_j`, `j ≥ 1`, lie in the support. -/
theorem _root_.CoreLean.RetainedVariational.SupportCollar.near {W : Set (Site (SequenceAverages.N0 S))}
    (hW : SupportCollar S W) {j : ℕ} (hj : 1 ≤ j) {x y : Site (SequenceAverages.N0 S)} (hx : S.ef x ∈ S.Ω j)
    (hy : dist (S.ef y) (S.ef x) ≤ 2 * a0 S) : y ∈ W := by
  have ha1 : a0 S ≤ sp S.L S.k 1 := by
    have h := S.sp_mono (Nat.zero_le 1)
    simpa only [sp, pow_zero, one_mul] using h
  exact hW y (S.ef x) (S.Ω_anti hj hx) (hy.trans (mul_le_mul_of_nonneg_left ha1 zero_le_two))

/-- A step of the lattice has the length `a₀` at most. -/
theorem dist_ef_add_unit (S : SeqDom) (z : Site (SequenceAverages.N0 S)) (ν : Fin 4) :
    dist (S.ef (z + unit _ ν)) (S.ef z) ≤ a0 S := by
  rw [SFBounds.ef_add_unit S z ν, dist_comm]
  refine (S.dist_bend 0 (S.ef z) ν).trans (le_of_eq ?_)
  simp only [sp, pow_zero, one_mul]

/-- **The plaquettes at the sites of a layer `Ω_j`, `j ≥ 1`, lie in the support.** -/
theorem _root_.CoreLean.RetainedVariational.SupportCollar.plaqIn {W : Set (Site (SequenceAverages.N0 S))}
    (hW : SupportCollar S W) {j : ℕ} (hj : 1 ≤ j) {x : Site (SequenceAverages.N0 S)} (hx : S.ef x ∈ S.Ω j)
    (μ ν : Fin 4) : PlaqIn W μ ν x := by
  have ha0 : 0 < a0 S := a0_pos S
  have h1 : ∀ ρ, dist (S.ef (x + unit _ ρ)) (S.ef x) ≤ a0 S := dist_ef_add_unit S x
  have h2 := dist_ef_add_unit S (x + unit _ μ) ν
  have h3 := dist_triangle (S.ef (x + unit _ μ + unit _ ν)) (S.ef (x + unit _ μ)) (S.ef x)
  exact ⟨hW.mem hj hx, hW.near hj hx (by linarith only [ha0, h1 μ]), hW.near hj hx (by linarith only [ha0, h1 ν]),
    hW.near hj hx (by linarith only [h1 μ, h2, h3])⟩

/-- **The bonds of a layer `Ω_j`, `j ≥ 1`, are interior bonds of the support.** -/
theorem _root_.CoreLean.RetainedVariational.SupportCollar.interior {W : Set (Site (SequenceAverages.N0 S))}
    (hW : SupportCollar S W) {j : ℕ} (hj : 1 ≤ j) {μ : Fin 4} {x : Site (SequenceAverages.N0 S)}
    (hx : S.ef x ∈ S.Ω j) (hx' : S.ef (x + unit _ μ) ∈ S.Ω j) : IsInteriorBond S W μ x := by
  have ha0 : 0 < a0 S := a0_pos S
  refine ⟨⟨hW.mem hj hx, hW.mem hj hx'⟩, fun ν _ => ⟨hW.plaqIn hj hx μ ν, ?_⟩⟩
  have h1 : dist (S.ef (x - unit _ ν)) (S.ef x) ≤ a0 S := by
    have h := dist_ef_add_unit S (x - unit _ ν) ν
    rwa [sub_add_cancel, dist_comm] at h
  have h2 := dist_ef_add_unit S (x - unit _ ν) μ
  have h3 := dist_triangle (S.ef (x - unit _ ν + unit _ μ)) (S.ef (x - unit _ ν)) (S.ef x)
  refine ⟨hW.near hj hx (by linarith only [ha0, h1]), hW.near hj hx (by linarith only [h1, h2, h3]), ?_, ?_⟩
  · rw [sub_add_cancel]; exact hW.mem hj hx
  · rw [add_right_comm, sub_add_cancel]; exact hW.mem hj hx'

/-- The plaquettes of a set read the field on its bonds. -/
theorem plaq_congr_in {n : ℕ} [NeZero n] {V W : Config N n} {F : Set (Site n)} (h : ∀ μ x, x ∈ bondsOf F μ → V μ x = W μ x)
    {μ ν : Fin 4} {x : Site n} (hP : PlaqIn F μ ν x) : plaq V μ ν x = plaq W μ ν x := by
  obtain ⟨h0, h1, h2, h3⟩ := hP
  have h3' : x + unit _ ν + unit _ μ ∈ F := by rw [add_right_comm]; exact h3
  exact SmallPlaquettes.plaq_congr _ _ μ ν x (h μ x ⟨h0, h1⟩) (h ν _ ⟨h1, h3⟩) (h μ _ ⟨h2, h3'⟩) (h ν x ⟨h0, h2⟩)

end CoreLean.RetainedSmallField

namespace CoreLean.RetainedUnit

open Lattices SeqDom SequenceAverages PairConcrete LatticePaths

variable {N : ℕ} {G : GaugeGroup N}

/-- **The current at an interior bond of a set reads the configuration on the bonds of the set.** -/
theorem current_eq_of_interior (T : SeqDom) (hG : G.LieInput) {W : Set (Site (SequenceAverages.N0 T))}
    {U V : Config N (SequenceAverages.N0 T)} (hUV : ∀ ν y, y ∈ W → y + unit _ ν ∈ W → U ν y = V ν y)
    {μ : Fin 4} {x : Site (SequenceAverages.N0 T)} (hx : RetainedSmallField.IsInteriorBond T W μ x) :
    current (aC T) hG U μ x = current (aC T) hG V μ x := by
  refine SupportCont.current_local (aC T) hG U V μ x fun ν hν => ?_
  have hE : ∀ y, PlaqIn W μ ν y → SupportCont.BondsAgree U V ν μ y := fun y hy =>
    ⟨hUV ν y hy.1 hy.2.2.1, hUV μ _ hy.2.2.1 (by rw [add_right_comm]; exact hy.2.2.2),
      hUV ν _ hy.2.1 hy.2.2.2, hUV μ y hy.1 hy.2.1⟩
  exact ⟨hE x (hx.2 ν hν).1, hE _ (hx.2 ν hν).2⟩

end CoreLean.RetainedUnit

namespace CoreLean.RetainedSmallField

open Lattices SeqDom SequenceAverages PairConcrete WalkLocal RetainedGauge RetainedVariational SequenceOperators
  LatticePaths

variable {N : ℕ} {G : GaugeGroup N} {S : SeqDom}

/-- **The bounds on a support read the configuration on the bonds of the support.** -/
theorem retainedBaseFieldBounds_congr {hG : G.LieInput} {W : Set (Site (SequenceAverages.N0 S))}
    {U V : Config N (SequenceAverages.N0 S)} {α : ℝ} (h : RetainedBaseFieldBounds (S := S) hG W U α)
    (hUV : ∀ μ x, x ∈ bondsOf W μ → V μ x = U μ x) : RetainedBaseFieldBounds (S := S) hG W V α := by
  intro j hj
  obtain ⟨h1, h2⟩ := h j hj
  refine ⟨fun μ ν x hP => ?_, fun μ x hx hx' h6 => ?_⟩
  · rw [plaq_congr_in hUV ⟨hP.1.1, hP.2.1.1, hP.2.2.1.1, hP.2.2.2.1⟩]
    exact h1 μ ν x hP
  · have hI : IsInteriorBond S W μ x := ⟨⟨hx.1, hx'.1⟩, fun ν hν =>
      ⟨⟨(h6 ν hν).1.1, (h6 ν hν).1.2.2.1, (h6 ν hν).1.2.1, by rw [add_right_comm]; exact (h6 ν hν).1.2.2.2⟩,
        ⟨(h6 ν hν).2.1, (h6 ν hν).2.2.2.1, (h6 ν hν).2.2.1, by rw [add_right_comm]; exact (h6 ν hν).2.2.2.2⟩⟩⟩
    have e := RetainedUnit.current_eq_of_interior S hG (fun ν y hy hy' => hUV ν y ⟨hy, hy'⟩) hI
    exact (congrArg norm e).trans_le (h2 μ x hx hx' h6)

/-- A supported configuration which is regular satisfies the bounds as a configuration of the torus. -/
theorem _root_.CoreLean.RetainedVariational.SupportedRegularField.baseBounds {hG : G.LieInput}
    {W : Set (Site (SequenceAverages.N0 S))} {U : Config N (SequenceAverages.N0 S)} {α : ℝ}
    (h : SupportedRegularField S hG W (restrictSupport S W U) α) : RetainedBaseFieldBounds (S := S) hG W U α :=
  retainedBaseFieldBounds_congr h.2 fun μ x hx => (support_config_value_on S W U μ x hx).symm

/-- **Criticality reads the configuration on the bonds of the support.** -/
theorem criticalField_congr {hG : G.LieInput} [NeZero N] {W : Set (Site (SequenceAverages.N0 S))} (hW : SupportCollar S W)
    (hRM : 2 * S.L ≤ S.R * S.L ^ S.mM) {U V : Config N (SequenceAverages.N0 S)} (h : CriticalField S hG U)
    (hUV : ∀ μ x, x ∈ bondsOf W μ → V μ x = U μ x) : CriticalField S hG V := by
  have h1 := (retained_support_critical_iff S hG W hW hRM U).1 h
  rw [← restrictSupport_congr hUV] at h1
  exact (retained_support_critical_iff S hG W hW hRM V).2 h1

end CoreLean.RetainedSmallField

end
