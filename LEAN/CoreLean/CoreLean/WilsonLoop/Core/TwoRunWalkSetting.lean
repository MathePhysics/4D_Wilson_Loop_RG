module

public import CoreLean.WilsonLoop.Core.FormGalerkin
public import CoreLean.WilsonLoop.Core.TwoRunOperatorDefects

/-!
# The torus setting of two runs: the same cubes, walks and determining points

The Supplement compares the walk families of two runs term by term, on the same cubes, the same
walks and the same determining points.  This file proves that they are the same, and fixes the data
and the quantifiers with which the closeness of the families is stated.

## Main definitions

* `SeqDom.IsLocalShift.IsTorusStep`: the torus setting of a step of two runs.
* `SeqDom.IsLocalShift.pointMap`, `scalarMap`, `formMap`: the maps `Π` of Supplement
  `def:two-run-families` on data at the sites, on `0`-forms, and on sources which are `1`-forms.
* `upperExp`, `oneCubeExp`, `vertexExp`: the exponents `β₀`, `η` and `γ_u`.
* `TwoRunWalkSetting`, with `IsAdmissible` and `IsClose`: corresponding quadruples with the walks on
  the torus, the conditions of Supplement `lem:two-run-one-cube`, and the closeness of two families
  with a gain `(a₀/a_n)^a`.
* `UniformlyOnTwoRuns`: the order of the quantifiers of the closeness of a family.

## Main statements

* `SeqDom.IsLocalShift.IsTorusStep.scale_eq`, `scale_fine_eq`: all cubes of `𝒟` have the scale `n`
  in run A and the scale `n + 1` in run B.
* `SeqDom.IsLocalShift.IsTorusStep.exists_cubeEquiv`: the cubes of `𝒟` of the two runs correspond.
* `SeqDom.IsLocalShift.exists_detEquiv`: the determining points of the two runs correspond.
* `IsSameWalk.linked_iff`, `IsSameWalk.compose`, `IsSameWalk.dist_le`: linked walks, composed walks
  and the distances `d_ω` of the same walks.
* `SeqDom.IsLocalShift.IsTorusStep.hWDir_eq`: the partition functions of the two runs agree.

## Implementation notes

* Linking, distances and determining points need only `Ω^B_1 = 𝕋`, the hypothesis `sh.E = univ`: the
  layers of the two runs then agree at all shared scales.  The cubes and the partition functions
  use the torus setting.
* `n ≥ 1` is needed: for `n = 0` a Dirichlet domain restricts the cubes of run A, which have the
  scale zero, and not those of run B, which have the scale one.
* `d_ω` is an infimum over sites, and run B has more sites: `IsSameWalk.dist_le` is an inequality.

## References

* Supplement `sec:two-run-families`, `def:two-run-families`, `lem:two-run-one-cube`,
  `prop:two-run-families`, `def:two-run-step`.
* Core `def:walk-cubes`, `lem:partition-of-unity`, `def:walk-expansion`, `lem:parameter-walks`.
-/

@[expose] public section

open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean

open Lattices SeqDom SequenceAverages SequenceIndex WalkBridge WalkLocal WalkFamilies

/-! ### Representatives on the torus -/

namespace PartitionUnity

/-- The representative in `(-ℓ/2, ℓ/2]` depends on the point of the circle only. -/
theorem rep_eq_rep_of_coe_eq {ℓ : ℝ} (hℓ : 0 < ℓ) {x y : ℝ}
    (h : (x : AddCircle ℓ) = (y : AddCircle ℓ)) : rep hℓ x = rep hℓ y := by
  obtain ⟨m, hm⟩ := AddSubgroup.mem_zmultiples_iff.1 (QuotientAddGroup.eq.1 h)
  have e : y = x + m * ℓ := by rw [zsmul_eq_mul] at hm; linarith
  rw [e, rep_add_int_mul]

/-- The function `φ` of a cube depends on the points of the torus of its centre and its argument
only (Core `lem:partition-of-unity`). -/
theorem phiT_congr {ℓ : ℝ} (hℓ : 0 < ℓ) (s : ℝ) {c c' x x' : Fin 4 → ℝ} (hc : qT ℓ c = qT ℓ c')
    (hx : qT ℓ x = qT ℓ x') : phiT hℓ s c x = phiT hℓ s c' x' := by
  refine Finset.prod_congr rfl fun μ _ ↦ congrArg (fun t ↦ prof (t / s)) ?_
  refine rep_eq_rep_of_coe_eq hℓ ?_
  rw [AddCircle.coe_sub, AddCircle.coe_sub]
  exact congrArg₂ (· - ·) (congrFun hx μ) (congrFun hc μ)

end PartitionUnity

namespace WalkFamilies

/-- A cube of the walks is determined by its scale and its centre (Core `def:walk-cubes`(i)). -/
theorem cube_ext {S : SeqDom} {hM : 12 ≤ S.L ^ S.mM} {hR : 12 * S.L ≤ S.R} {q q' : Cube S hM hR}
    (hs : (q.1 : ℕ) = q'.1) (hc : cubeC hM hR (q := q) = cubeC hM hR (q := q')) : q = q' := by
  obtain ⟨i, c⟩ := q
  obtain ⟨i', c'⟩ := q'
  obtain rfl : i = i' := Fin.ext hs
  refine congrArg _ (funext fun μ ↦ ZMod.val_injective _ ?_)
  have hsi := (toScales S hM hR).s_pos i
  have hℓ : (toScales S hM hR).ℓ = (toScales S hM hR).P i * (toScales S hM hR).s i :=
    (toScales S hM hR).hP' i
  have : Fact (0 < (toScales S hM hR).ℓ) := ⟨(toScales S hM hR).hℓ⟩
  have hmem (a : ZMod ((toScales S hM hR).P i)) : PartitionUnity.corner ((toScales S hM hR).s i) a ∈
      Set.Ico 0 (0 + (toScales S hM hR).ℓ) := by
    have ha : (a.val : ℝ) + 1 ≤ (toScales S hM hR).P i := by exact_mod_cast a.val_lt
    rw [hℓ, PartitionUnity.corner]
    constructor <;> nlinarith [(a.val.cast_nonneg : (0 : ℝ) ≤ a.val)]
  have h := (AddCircle.coe_eq_coe_iff_of_mem_Ico (hmem (c μ)) (hmem (c' μ))).1 (congrFun hc μ)
  simp only [PartitionUnity.corner, mul_right_inj' hsi.ne', add_left_inj, Nat.cast_inj] at h
  exact h

end WalkFamilies

/-! ### The setting -/

namespace Lattices.SeqDom

namespace IsLocalShift

/-- The torus setting of a step of two runs (Supplement `def:two-run-step`): all domains are the
torus up to the scale `n`, and the layers end there. -/
structure IsTorusStep {A : SeqDom} (sh : A.IsLocalShift) (n : ℕ) : Prop where
  /-- `n ≥ 1`. -/
  one_le : 1 ≤ n
  /-- `n ≤ k`. -/
  le : n ≤ A.k
  /-- `Ω_j = 𝕋` for `j ≤ n`. -/
  Ω_eq : ∀ j ≤ n, A.Ω j = Set.univ
  /-- `Ω_{n+1} = ∅`. -/
  Ω_succ_eq : A.Ω (n + 1) = ∅
  /-- `Ω^B_1 = 𝕋`. -/
  E_eq : sh.E = Set.univ

variable {A : SeqDom} {sh : A.IsLocalShift} {n : ℕ}

namespace IsTorusStep

/-- The sequence of run A is full of the order `n`. -/
theorem isFull (h : sh.IsTorusStep n) : A.IsFull n := isFull_of_eq_univ h.Ω_eq h.Ω_succ_eq

/-- The sequence of run B is full of the order `n + 1`. -/
theorem isFull_fine (h : sh.IsTorusStep n) : sh.fine.IsFull (n + 1) := h.isFull.fine sh h.E_eq

end IsTorusStep

/-! ### The maps `Π` -/

section Maps

variable {N : ℕ} (sh)

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ

/-- **The map `Π` on data at the sites**, the identity: the values at the sites of `T^{(0)}` of run
A (Supplement `def:two-run-families`). -/
def pointMap (f : Site (SequenceAverages.N0 sh.fine) → Mat) : Site (SequenceAverages.N0 A) → Mat :=
  fun x ↦ f (sh.exists_fine_ef_eq x).choose

variable {sh} in
/-- `(Π f)(x) = f(x)`, the site `x` of run A read as a site of run B. -/
theorem pointMap_apply (f : Site (SequenceAverages.N0 sh.fine) → Mat)
    {x : Site (SequenceAverages.N0 A)} {z : Site (SequenceAverages.N0 sh.fine)}
    (hz : sh.fine.ef z = A.ef x) : sh.pointMap f x = f z :=
  congrArg f (GridMaps.ef_inj ((sh.exists_fine_ef_eq x).choose_spec.trans hz.symm))

/-- **The map `Π = Q'_1`** on fields and on sources which are `0`-forms (Supplement
`def:two-run-families`). -/
abbrev scalarMap (U : Config N (SequenceAverages.N0 sh.fine)) :
    Form0 N (SequenceAverages.N0 sh.fine) →ₗ[ℂ] Form0 N (SequenceAverages.N0 A) :=
  SequenceOperators.firstQp (h := hS A) (m := A.mT) (k := A.k) U

/-- **The map `Π = 𝓛ᵀ`** on sources which are `1`-forms (Supplement `def:two-run-families`). -/
abbrev formMap (U : Config N (SequenceAverages.N0 sh.fine)) :
    Form1 N (SequenceAverages.N0 sh.fine) →ₗ[ℂ] Form1 N (SequenceAverages.N0 A) :=
  MultiscaleAverages.firstFormLiftT (h := hS A) (m := A.mT) (k := A.k) U

end Maps

/-! ### Distances and determining points -/

/-- **The weighted distances of the two runs agree** if `Ω^B_1 = 𝕋` (Supplement
`sec:two-run-families`): the weight `a_j⁻¹` is the same at every point of the torus. -/
theorem fine_dd_eq (hE : sh.E = Set.univ) (w v : Tor (ellT A.L A.mT)) :
    sh.fine.toContSeq.dd w v = A.toContSeq.dd w v := by
  have hw (x : Tor (ellT A.L A.mT)) :
      sh.fine.toContSeq.D.weight x = A.toContSeq.D.weight x := by
    rw [DomainData.weight, DomainData.weight, sh.fine_scale x (hE ▸ Set.mem_univ x), A.D_a,
      sh.fine.D_a]
    exact congrArg Inv.inv (A.sp_shift _)
  have hlen (p : TPath (ellT A.L A.mT) w v) :
      wlen sh.fine.toContSeq.D p.γ 0 p.T = wlen A.toContSeq.D p.γ 0 p.T :=
    MeasureTheory.lintegral_congr fun t ↦ by rw [wIntegrand, wIntegrand, hw]
  exact congrArg ENNReal.toReal (iInf_congr hlen)

/-- The weighted distance of two sites of run A is that of the same sites of run B, if
`Ω^B_1 = 𝕋`. -/
theorem fine_dF_eq (hE : sh.E = Set.univ) {x y : Site (SequenceAverages.N0 A)}
    {w z : Site (SequenceAverages.N0 sh.fine)} (hw : sh.fine.ef w = A.ef x)
    (hz : sh.fine.ef z = A.ef y) : sh.fine.dF w z = A.dF x y := by
  rw [sh.fine.dF_eq, A.dF_eq, hw, hz]
  exact fine_dd_eq hE _ _

/-- **The points of `𝐁` of run B are points of `𝐁` of run A** if `Ω^B_1 = 𝕋` (Supplement
`sec:two-run-families`): run B has no layer at its scale zero. -/
theorem exists_bp_ef_eq_of_fine (hE : sh.E = Set.univ) (z : Bp sh.fine) :
    ∃ y : Bp A, sh.fine.ef z.1 = A.ef y.1 := by
  obtain ⟨j, hj, hz⟩ := sh.fine.mem_BF.1 ((sh.fine.mem_detB_iff z.1).1 z.2)
  cases j with
  | zero => exact absurd (hE ▸ Set.mem_univ _ : sh.fine.ef z.1 ∈ sh.E) hz.2
  | succ j =>
    rw [sh.fine_Γ_succ] at hz
    have hm : sh.fine.ef z.1 ∈ A.toContSeq.BF := A.mem_BF.2 ⟨j, Nat.le_of_succ_le_succ hj, hz.1⟩
    rw [← A.image_detB] at hm
    obtain ⟨y, hy, he⟩ := Finset.mem_image.1 hm
    exact ⟨⟨y, hy⟩, he.symm⟩

/-- **The determining sets of the two runs are the same** if `Ω^B_1 = 𝕋` (Supplement
`sec:two-run-families`). -/
theorem exists_detEquiv (hE : sh.E = Set.univ) :
    ∃ e : Bp A ≃ Bp sh.fine, ∀ y, sh.fine.ef (e y).1 = A.ef y.1 := by
  choose f hf using sh.exists_bp_ef_eq hE
  refine ⟨Equiv.ofBijective f ⟨fun y y' h ↦ ?_, fun z ↦ ?_⟩, hf⟩
  · exact Subtype.ext (GridMaps.ef_inj ((hf y).symm.trans (h ▸ hf y')))
  · obtain ⟨y, hy⟩ := exists_bp_ef_eq_of_fine hE z
    exact ⟨y, Subtype.ext (GridMaps.ef_inj ((hf y).trans hy.symm))⟩

end IsLocalShift

end Lattices.SeqDom

namespace WilsonLoop

theorem TwoRunGeometry.isTorusStep {ν : TwoRunNumbers} (Γ : TwoRunGeometry ν) :
    Γ.shift.IsTorusStep Γ.n :=
  ⟨Γ.one_le_n, Γ.n_le, Γ.Ω_eq, Γ.Ω_succ_eq, Γ.E_eq⟩

section Geometry

variable {A : SeqDom} {sh : A.IsLocalShift} {n : ℕ} {hM : 12 ≤ A.L ^ A.mM} {hR : 12 * A.L ≤ A.R}
  {hM' : 12 ≤ sh.fine.L ^ sh.fine.mM} {hR' : 12 * sh.fine.L ≤ sh.fine.R}
  {ΩA : Set (Tor (ellT A.L A.mT))} {ΩB : Set (Tor (ellT sh.fine.L sh.fine.mT))}
  {hD : GridDirichlet A hM hR ΩA} {hD' : GridDirichlet sh.fine hM' hR' ΩB} {RW RW' : ℕ}

/-! ### The same cubes -/

/-- A cube of run A is the same cube as at most one cube of run B. -/
theorem IsSameCube.right_unique {q : Cube A hM hR} {q₁ q₂ : Cube sh.fine hM' hR'}
    (h₁ : IsSameCube sh q q₁) (h₂ : IsSameCube sh q q₂) : q₁ = q₂ :=
  cube_ext (h₁.1.trans h₂.1.symm) (h₁.2.trans h₂.2.symm)

/-- A cube of run B is the same cube as at most one cube of run A. -/
theorem IsSameCube.left_unique {q₁ q₂ : Cube A hM hR} {q : Cube sh.fine hM' hR'}
    (h₁ : IsSameCube sh q₁ q) (h₂ : IsSameCube sh q₂ q) : q₁ = q₂ :=
  cube_ext (Nat.succ_injective (h₁.1.symm.trans h₂.1)) (h₁.2.symm.trans h₂.2)

/-- The enlargements of the same cube have the same sites of run A. -/
theorem IsSameCube.mem_enl_iff_of_ef_eq {q : Cube A hM hR} {q' : Cube sh.fine hM' hR'}
    (h : IsSameCube sh q q') (r : ℕ) {x : Site (SequenceAverages.N0 A)}
    {z : Site (SequenceAverages.N0 sh.fine)} (hz : sh.fine.ef z = A.ef x) :
    z ∈ enl q' r ↔ x ∈ enl q r := by
  rw [h.mem_enl_iff, hz]
  rfl

/-- The functions `φ_□` of the same cube agree (Core `lem:partition-of-unity`). -/
theorem IsSameCube.φ_eq {q : Cube A hM hR} {q' : Cube sh.fine hM' hR'} (h : IsSameCube sh q q')
    {x : Site (SequenceAverages.N0 A)} {z : Site (SequenceAverages.N0 sh.fine)}
    (hz : sh.fine.ef z = A.ef x) :
    (toScales sh.fine hM' hR').φ q' (WalkBridge.lift sh.fine z) =
      (toScales A hM hR).φ q (WalkBridge.lift A x) := by
  have hs : (toScales sh.fine hM' hR').s q'.1 = (toScales A hM hR).s q.1 := by
    rw [h.1]
    exact congrArg (((A.L ^ A.mM : ℕ) : ℝ) * ·) (A.sp_shift q.1)
  have hc := h.2
  unfold cubeC at hc
  unfold PartitionUnity.Scales.φ
  rw [hs] at hc ⊢
  exact PartitionUnity.phiT_congr _ _ hc hz

end Geometry

end WilsonLoop

namespace Lattices.SeqDom.IsLocalShift.IsTorusStep

open WilsonLoop

variable {A : SeqDom} {sh : A.IsLocalShift} {n : ℕ} {hM : 12 ≤ A.L ^ A.mM} {hR : 12 * A.L ≤ A.R}
  {hM' : 12 ≤ sh.fine.L ^ sh.fine.mM} {hR' : 12 * sh.fine.L ≤ sh.fine.R}
  {ΩA : Set (Tor (ellT A.L A.mT))} {ΩB : Set (Tor (ellT sh.fine.L sh.fine.mT))}
  {hD : GridDirichlet A hM hR ΩA} {hD' : GridDirichlet sh.fine hM' hR' ΩB}

/-- **All cubes of `𝒟` of run A have the scale `n`** (Supplement `def:two-run-step`). -/
theorem scale_eq (h : sh.IsTorusStep n) {q : Cube A hM hR}
    (hq : (toDomainsDirichlet A hM hR hD).InD q) : (q.1 : ℕ) = n :=
  h.isFull.cube_scale_eq hD hq

/-- **All cubes of `𝒟` of run B have the scale `n + 1`** (Supplement `def:two-run-step`): there is
none at the additional scale. -/
theorem scale_fine_eq (h : sh.IsTorusStep n) {q : Cube sh.fine hM' hR'}
    (hq : (toDomainsDirichlet sh.fine hM' hR' hD').InD q) : (q.1 : ℕ) = n + 1 :=
  h.isFull_fine.cube_scale_eq hD' hq

/-- **The cubes of `𝒟` of the two runs correspond** (Supplement `def:two-run-step`: the cubes of the
walks of the two runs are the same). -/
theorem exists_cubeEquiv (h : sh.IsTorusStep n) :
    ∃ e : DCube hD ≃ DCube hD', ∀ q, IsSameCube sh q.1 (e q).1 := by
  choose f hf hs using fun q : DCube hD ↦ exists_isSameCube hD hD' h.E_eq q.2
  refine ⟨Equiv.ofBijective (fun q ↦ ⟨f q, hf q⟩) ⟨fun q₁ q₂ e ↦ ?_, fun q ↦ ?_⟩, hs⟩
  · have hf₁₂ : f q₁ = f q₂ := congrArg Subtype.val e
    exact Subtype.ext ((hs q₁).left_unique (hf₁₂.symm ▸ hs q₂))
  · obtain ⟨q₀, hq₀, h₀⟩ := exists_isSameCube_of_fine hD hD' h.E_eq (h.Ω_eq 1 h.one_le) q.2
    exact ⟨⟨q₀, hq₀⟩, Subtype.ext ((hs _).right_unique h₀)⟩

/-- The same cube belongs to `𝒟` in both runs or in neither. -/
theorem inD_iff (h : sh.IsTorusStep n) {q : Cube A hM hR} {q' : Cube sh.fine hM' hR'}
    (hqq : IsSameCube sh q q') :
    (toDomainsDirichlet sh.fine hM' hR' hD').InD q' ↔ (toDomainsDirichlet A hM hR hD).InD q := by
  constructor
  · intro hq'
    obtain ⟨q₀, hq₀, h₀⟩ := exists_isSameCube_of_fine hD hD' h.E_eq (h.Ω_eq 1 h.one_le) hq'
    exact hqq.left_unique h₀ ▸ hq₀
  · intro hq
    obtain ⟨q₀, hq₀, h₀⟩ := exists_isSameCube hD hD' h.E_eq hq
    exact hqq.right_unique h₀ ▸ hq₀

/-- The sums `N² = Σ_□ φ_□²` of the two runs agree (Core `lem:partition-of-unity`). -/
theorem N2_eq (h : sh.IsTorusStep n) {x : Site (SequenceAverages.N0 A)}
    {z : Site (SequenceAverages.N0 sh.fine)} (hz : sh.fine.ef z = A.ef x) :
    (toDomainsDirichlet sh.fine hM' hR' hD').N2 (WalkBridge.lift sh.fine z) =
      (toDomainsDirichlet A hM hR hD).N2 (WalkBridge.lift A x) := by
  classical
  obtain ⟨e, he⟩ := h.exists_cubeEquiv (hD := hD) (hD' := hD')
  unfold PartitionUnity.Domains.N2
  rw [← Finset.sum_filter, ← Finset.sum_filter,
    Finset.sum_subtype (p := (toDomainsDirichlet sh.fine hM' hR' hD').InD) _ (by simp),
    Finset.sum_subtype (p := (toDomainsDirichlet A hM hR hD).InD) _ (by simp)]
  exact (Fintype.sum_equiv e _ _ fun q ↦ by rw [(he q).φ_eq hz]).symm

/-- **The partition functions `h_□` of the two runs agree** (Supplement `lem:two-run-calculus`(ii);
Core `lem:partition-of-unity`) at the sites of run A. -/
theorem hWDir_eq (h : sh.IsTorusStep n) {q : Cube A hM hR} {q' : Cube sh.fine hM' hR'}
    (hqq : IsSameCube sh q q') {x : Site (SequenceAverages.N0 A)}
    {z : Site (SequenceAverages.N0 sh.fine)} (hz : sh.fine.ef z = A.ef x) :
    hWDir sh.fine hM' hR' hD' q' z = hWDir A hM hR hD q x := by
  classical
  unfold hWDir PartitionUnity.Domains.hpu
  rw [h.N2_eq (hD := hD) hz, hqq.φ_eq hz]
  exact if_congr (h.inD_iff hqq) rfl rfl

end Lattices.SeqDom.IsLocalShift.IsTorusStep

namespace WilsonLoop

/-! ### The same walks -/

section Walks

variable {A : SeqDom} {sh : A.IsLocalShift} {hM : 12 ≤ A.L ^ A.mM} {hR : 12 * A.L ≤ A.R}
  {hM' : 12 ≤ sh.fine.L ^ sh.fine.mM} {hR' : 12 * sh.fine.L ≤ sh.fine.R}
  {ΩA : Set (Tor (ellT A.L A.mT))} {ΩB : Set (Tor (ellT sh.fine.L sh.fine.mT))}
  {hD : GridDirichlet A hM hR ΩA} {hD' : GridDirichlet sh.fine hM' hR' ΩB} {RW RW' : ℕ}

/-- The first cubes of the same walk have the same radius. -/
theorem IsSameWalk.first_snd {ω : RWalk hD RW} {ω' : RWalk hD' RW'} (h : IsSameWalk sh ω ω') :
    ω'.first.2 = ω.first.2 := by
  have := h.get (List.length_pos_of_ne_nil ω.ne) (List.length_pos_of_ne_nil ω'.ne)
  simpa only [RWalk.first, List.head_eq_getElem, List.get_eq_getElem] using this.2

/-- The last cubes of the same walk are the same cube with the same radius. -/
theorem IsSameWalk.last {ω : RWalk hD RW} {ω' : RWalk hD' RW'} (h : IsSameWalk sh ω ω') :
    IsSameCube sh ω.last.1 ω'.last.1 ∧ ω'.last.2 = ω.last.2 := by
  have hl : ω'.cubes.length - 1 = ω.cubes.length - 1 := by rw [h.length_eq]
  have := h.get (Nat.sub_one_lt (List.length_pos_of_ne_nil ω.ne).ne')
    (hl ▸ Nat.sub_one_lt (List.length_pos_of_ne_nil ω'.ne).ne')
  simpa only [RWalk.last, List.getLast_eq_getElem, List.get_eq_getElem, hl] using this

/-- **The same walks are linked in both runs or in neither** (Supplement `lem:two-run-calculus`(i);
Core `lem:walk-expansion-product`): the determining points are the same. -/
theorem IsSameWalk.linked_iff (hE : sh.E = Set.univ) {ω₁ ω₂ : RWalk hD RW} {ω₁' ω₂' : RWalk hD' RW'}
    (h₁ : IsSameWalk sh ω₁ ω₁') (h₂ : IsSameWalk sh ω₂ ω₂') :
    ω₁'.Linked ω₂' ↔ ω₁.Linked ω₂ := by
  obtain ⟨e, he⟩ := IsLocalShift.exists_detEquiv hE
  refine (Equiv.exists_congr e fun y ↦ ?_).symm
  rw [h₁.last.2, h₂.first_snd]
  exact and_congr (h₁.last.1.mem_enl_iff_of_ef_eq _ (he y)).symm
    (h₂.first.mem_enl_iff_of_ef_eq _ (he y)).symm

/-- **The composed walks of the same walks are the same** (Supplement `lem:two-run-calculus`(i)). -/
theorem IsSameWalk.compose {ω₁ ω₂ : RWalk hD RW} {ω₁' ω₂' : RWalk hD' RW'}
    (h₁ : IsSameWalk sh ω₁ ω₁') (h₂ : IsSameWalk sh ω₂ ω₂') (hl : ω₁.Linked ω₂)
    (hl' : ω₁'.Linked ω₂') : IsSameWalk sh (RWalk.compose hl) (RWalk.compose hl') :=
  List.rel_append h₁ h₂

/-- **`d_{ω'}(y, y') ≤ d_ω(y, y')`** for the same walk `ω'` of run B (Core `lem:parameter-walks`),
at the points of run A: the infimum of run B is over more sites, and the weighted distances
agree. -/
theorem IsSameWalk.dist_le (hE : sh.E = Set.univ) {ω : RWalk hD RW} {ω' : RWalk hD' RW'}
    (hω : IsSameWalk sh ω ω') {y y' : Site (SequenceAverages.N0 A)}
    {z z' : Site (SequenceAverages.N0 sh.fine)} (hz : sh.fine.ef z = A.ef y)
    (hz' : sh.fine.ef z' = A.ef y') : ω'.dist z z' ≤ ω.dist y y' := by
  rw [ω.dist_eq, ω'.dist_eq]
  refine le_csInf (ω.costs_nonempty y y') ?_
  rintro _ ⟨p, hp, rfl⟩
  choose g hg using sh.exists_fine_ef_eq
  refine csInf_le (ω'.costs_bdd z z') ⟨fun l ↦ g (p l), fun l hl ↦ ?_, ?_⟩
  · obtain ⟨hc, hr⟩ := hω.get (hω.length_eq ▸ hl) hl
    simp only [List.get_eq_getElem] at hc hr
    rw [hr]
    exact (hc.mem_enl_iff_of_ef_eq _ (hg _)).2 (hp l _)
  · simp only [pathCost, hω.length_eq, IsLocalShift.fine_dF_eq hE (hg _) (hg _),
      IsLocalShift.fine_dF_eq hE hz (hg _), IsLocalShift.fine_dF_eq hE (hg _) hz']

end Walks

/-! ### The exponents -/

/-- The exponent `β₀ = ½(1 + β)` of run B (Supplement `def:two-run-families`). -/
abbrev upperExp (β : ℝ) : ℝ := (1 + β) / 2

/-- The exponent `η` of Supplement `lem:two-run-one-cube`. -/
def oneCubeExp (β : ℝ) : ℝ := upperExp β * (upperExp β - β) / (2 * (1 + upperExp β))

/-- The exponent `γ_u` after its decrease before Supplement `lem:two-run-vertex`. -/
def vertexExp (β : ℝ) : ℝ := oneCubeExp β * (upperExp β - β) / (4 + upperExp β)

theorem TwoRunNumbers.γu_eq (ν : TwoRunNumbers) : ν.γu = vertexExp ν.β := rfl

/-! ### Corresponding quadruples -/

/-- **Corresponding quadruples of two runs with the walks on the torus** (Supplement
`def:two-run-families`, `def:two-run-step`): the data on which the families of the two runs are
compared. -/
structure TwoRunWalkSetting (N : ℕ) where
  /-- The sequence of run A, with the block size of the walks. -/
  A : SeqDom
  /-- The sequence of run B is `sh.fine`. -/
  sh : A.IsLocalShift
  /-- The scale of the step. -/
  n : ℕ
  /-- The bound of the block size of the walks. -/
  hM : 12 ≤ A.L ^ A.mM
  /-- The bound of the separation. -/
  hR : 12 * A.L ≤ A.R
  /-- The layers of the local sequences have the width `L^e`. -/
  e : ℕ
  /-- The block size of the local sequences is `L^{m'}`. -/
  m' : ℕ
  /-- `m' < e`. -/
  hme : m' + 1 ≤ e
  /-- `e < m_M`. -/
  heM : e + 1 ≤ A.mM
  /-- The Dirichlet domain. -/
  ΩD : Set (Tor (ellT A.L A.mT))
  /-- The Dirichlet domain is a union of cubes of the walks of run A. -/
  hD : GridDirichlet A hM hR ΩD
  /-- The Dirichlet domain is a union of cubes of the walks of run B. -/
  hD' : GridDirichlet sh.fine hM hR ΩD
  /-- The Dirichlet domain is the torus. -/
  ΩD_eq : ΩD = Set.univ
  /-- The domains are those of the torus setting. -/
  torus : sh.IsTorusStep n
  /-- The set of the quadruples. -/
  Y : Set (Tor (ellT A.L A.mT))
  /-- The quadruple of run B. -/
  Φ : Quad sh.fine N

namespace TwoRunWalkSetting

variable {N : ℕ} (W : TwoRunWalkSetting N)

instance : Fact (W.A.IsWide W.ΩD) := ⟨Or.inl W.ΩD_eq⟩

instance : Fact (W.sh.fine.IsWide W.ΩD) := ⟨Or.inl W.ΩD_eq⟩

theorem hM' : 12 ≤ W.sh.fine.L ^ W.sh.fine.mM := W.hM

theorem hR' : 12 * W.sh.fine.L ≤ W.sh.fine.R := W.hR

theorem heM' : W.e + 1 ≤ W.sh.fine.mM := W.heM

/-- The quadruple of run A (Supplement `def:two-run-step`(ii)). -/
abbrev ΦA : Quad W.A N := W.sh.quadMap W.Φ

/-- `a₀/a_n`. -/
def gain : ℝ := a0 W.A / sp W.A.L W.A.k W.n

theorem gain_pos : 0 < W.gain := div_pos (a0_pos W.A) (SeqDom.sp_pos W.A.Lpos W.n)

/-- `a₀/a_n = L^{-n}`. -/
theorem gain_eq : W.gain = ((W.A.L : ℝ) ^ W.n)⁻¹ := by
  have := a0_pos W.A
  rw [gain, sp, div_mul_cancel_right₀ this.ne']

theorem gain_le_one : W.gain ≤ 1 := by
  rw [gain_eq]
  exact inv_le_one_of_one_le₀ (one_le_pow₀ (by exact_mod_cast W.A.Lpos))

/-- **The conditions of Supplement `lem:two-run-one-cube`**: the thresholds `m₀`, `e₀`, the block
size `L^{mM}` of the walks, and admissibility of both quadruples on `Y` at both exponents. -/
structure IsAdmissible [NeZero N] (G : GaugeGroup N) (L RW RX m₀ e₀ mM : ℕ) (β cc cE γ : ℝ) :
    Prop where
  /-- The scale factor is `L`. -/
  L_eq : W.A.L = L
  /-- The block size of the walks is `L^{mM}`. -/
  mM_eq : W.A.mM = mM
  /-- The threshold of the block size of the local sequences. -/
  le_m : m₀ ≤ W.m'
  /-- The threshold of the width of their layers. -/
  le_e : e₀ ≤ W.e
  /-- The separation of the local sequences. -/
  width : 21 * L ≤ L ^ (W.e - W.m')
  /-- The separation which the count of the linked walks uses (Core
  `def:parameter-operators`(i)). -/
  sep : 27 * ((20 + 2 * RW) * W.A.L) ≤ W.A.R
  /-- The torus is large against the cubes of the walks. -/
  ten_mul_lt : 10 * W.A.L ^ W.A.mM < W.A.L ^ W.A.mT
  /-- The configuration of run B is a gauge field. -/
  gauge : LatticeKappa.IsGField G W.Φ.U
  /-- `K` is a `2`-form. -/
  skew : ∀ μ μ' x, W.Φ.K μ μ' x = -W.Φ.K μ' μ x
  /-- The quadruple of run A is admissible at both exponents. -/
  admA : ∀ b, b = β ∨ b = upperExp β → WalkFamilies.Admissible W.hD RW
    (QXT (S := W.A) (hM := W.hM) (hR := W.hR) G cc cE RX γ b) (W.A.ef ⁻¹' W.Y) W.ΦA
  /-- The quadruple of run B is admissible at both exponents. -/
  admB : ∀ b, b = β ∨ b = upperExp β → WalkFamilies.Admissible W.hD' RW
    (QXT (S := W.sh.fine) (hM := W.hM) (hR := W.hR) G cc cE RX γ b) (W.sh.fine.ef ⁻¹' W.Y) W.Φ

/-- **Closeness of two families at the quadruples of the setting, with the gain `(a₀/a_n)^a`**
(Supplement `def:two-run-families`, `lem:two-run-one-cube`, `prop:two-run-families`), with one
constant for (W3) and for the defect. -/
def IsClose {RW : ℕ} {E₁ E₂ F₁ F₂ : Type*} [NormedAddCommGroup E₁] [NormedSpace ℂ E₁]
    [NormedAddCommGroup E₂] [NormedSpace ℂ E₂] [NormedAddCommGroup F₁] [NormedSpace ℂ F₁]
    [NormedAddCommGroup F₂] [NormedSpace ℂ F₂] {IA IB : Type}
    (κ₁ : ObjKind (N := N) (S := W.sh.fine) F₁) (κ₂ : ObjKind (N := N) (S := W.A) E₂)
    (π₁ : F₁ → E₁) (π₂ : F₂ → E₂) (ωA : IA → RWalk W.hD RW) (KA : IA → Quad W.A N → E₁ →L[ℂ] E₂)
    (ωB : IB → RWalk W.hD' RW) (KB : IB → Quad W.sh.fine N → F₁ →L[ℂ] F₂) (p : ℤ) (C a δ : ℝ) :
    Prop :=
  AreCloseFamiliesAt W.sh κ₁ κ₂ π₁ π₂ W.Y ωA KA ωB KB W.ΦA W.Φ p C (C * W.gain ^ a) δ

end TwoRunWalkSetting

/-- **The quantifiers of the closeness of a family** (Supplement `def:two-run-families`,
`lem:two-run-one-cube`, `prop:two-run-families`): the thresholds, the smallness `c` of the cubes
and the rate `δ` precede the block size `L^{mM}` of the walks, and the constant `C` and the bound
`γ₀` of the second entry follow it.  All of them precede the two runs, the step and the
quadruples. -/
def UniformlyOnTwoRuns {N : ℕ} [NeZero N] (G : GaugeGroup N) (L RW RX : ℕ) (β : ℝ)
    (P : TwoRunWalkSetting N → (C δ γ : ℝ) → Prop) : Prop :=
  ∃ (m₀ e₀ mw : ℕ) (c δ : ℝ), 0 < c ∧ 0 < δ ∧ ∀ mM ≥ mw, ∃ C > 0, ∃ γ₀ > 0,
    ∀ cc cE γ, 0 < cc → cc ≤ c → 0 < cE → cE ≤ min c cc → 0 < γ → γ ≤ γ₀ →
    ∀ W : TwoRunWalkSetting N, W.IsAdmissible G L RW RX m₀ e₀ mM β cc cE γ → P W C δ γ

end WilsonLoop
end CoreLean
