module

public import CoreLean.ZoneFull
public import CoreLean.WilsonLoop.Core.DeterminingSetBridge
public import CoreLean.WilsonLoop.Core.SequenceTruncate

@[expose] public section

/-!
# The determining set of the torus sequence

The sequence `Ω_1 = ⋯ = Ω_p = 𝕋`, `Ω_i = ∅` for `i > p`, has the single layer `Γ_p = T^{(p)}`
(Core `eq:layers`): its determining set `𝐁` is the lattice `T^{(p)}`, the bonds of its layers are
the bonds of `T^{(p)}`, and the group `𝒢_𝐁` (Core `def:regular-fields`) consists of the gauge
transformations equal to `1` at the points of `T^{(p)}`.  Such a transformation therefore acts
trivially on the data of the sequence (the step "`u ∈ 𝒢_𝐁`, for which `V^u = V`" of the proof of
`lem:problem-covariance`), with no condition on the separation.

The sequence has three formalisations: upstream's `fullSeq` (`RetainedRegularTerms.lean`), the
minimal sequence of the torus `zoneT S Q univ p` of the polarisation (`PolarisationChart.lean`,
with the same domains, `zone_univ_Ω_eq`), and our `DomainSeq.torus` (`SequenceTruncate.lean`).
This file reads `FixesDetermining` and `𝒢_𝐁` on each of them as "`= 1` at the points of
`T^{(p)}`", and shows that such transformations fix the data of `fullSeq`.

## Main statements

* `CoreLean.RetainedAxialRepresentative.FixesDetermining.apply_crd_zero_eq_one`: a transformation
  which fixes the determining set is `1` at the fine site of every point of it.
* `CoreLean.RetainedSmallField.fixesDetermining_fullSeq_iff`: on `fullSeq S p`, `FixesDetermining`
  says `u = 1` at the points of `T^{(p)}`; `fixesDetermining_zoneT_univ_iff`: the same on the
  minimal sequence of the torus.
* `CoreLean.RetainedSmallField.gaugeLayerData_fullSeq_eq_self`: such a transformation fixes the
  data of `fullSeq`.
* `CoreLean.WilsonLoop.DomainSeq.mem_torus_detGauges_iff`: `u ∈ 𝒢_𝐁` of the torus sequence iff
  `u = 1` at the centres of the cells of `T^{(p)}`.
* `CoreLean.WilsonLoop.DomainSeq.forall_mem_TL_crd_zero_iff`: a property of the fine sites of the
  points of `T^{(p)}` (upstream's language) is the property of the centres of the cells of
  `T^{(p)}` (ours).

## References

* Core `eq:layers`, `def:regular-fields`, `lem:problem-covariance`, `def:regular-terms`(iv).
-/

open Set

noncomputable section

namespace CoreLean

open Lattices SeqDom SequenceAverages SequenceIndex RetainedAxialRepresentative RetainedVariational

variable {N : ℕ}

local notation "GLN" => (Matrix (Fin N) (Fin N) ℂ)ˣ

/-! ### Upstream's determining set -/

/-- **A transformation which fixes the determining set is `1` at the fine site of every point of
it**: the fine site `SFCov.ups j (crd j y)` of a point `(j, y)` of `𝐁` is `crd 0 y`
(`ups_crd`). -/
theorem RetainedAxialRepresentative.FixesDetermining.apply_crd_zero_eq_one {S : SeqDom}
    {u : Site (SequenceAverages.N0 S) → GLN} (hu : FixesDetermining S u) {q : ℕ × _}
    (hq : q ∈ S.detSet) : u (crd S 0 q.2) = 1 := by
  rw [← RetainedGauge.ups_crd S hq.1 hq.2.1.2]
  exact hu ⟨q, hq⟩

namespace RetainedSmallField

variable (S : SeqDom) {p : ℕ} (hp : p ≤ S.k)

/-- **The determining set of `fullSeq S p` is `T^{(p)}`**, at the scale `p`: its only layer is
`Γ_p = T^{(p)}`. -/
theorem mem_detSet_fullSeq_iff {q : ℕ × Tor (ellT S.L S.mT)} :
    q ∈ (fullSeq S p hp).detSet ↔ q.1 = p ∧ q.2 ∈ S.TL p := by
  obtain ⟨i, y⟩ := q
  change (i ≤ S.k ∧ (y ∈ (if i ≤ p then univ else ∅) ∧ y ∈ S.TL i) ∧
    y ∉ (if i + 1 ≤ p then univ else ∅)) ↔ _
  constructor
  · rintro ⟨-, ⟨h₁, h₂⟩, h₃⟩
    obtain rfl : i = p := by
      split_ifs at h₁ h₃ <;> simp_all
      omega
    exact ⟨rfl, h₂⟩
  · rintro ⟨rfl, hy⟩
    simp [hp, hy]

/-- **The bonds of the layers of `fullSeq S p` are bonds of `T^{(p)}`**: their scale is `p`. -/
theorem _root_.CoreLean.SequenceIndex.LBond.scale_fullSeq {S : SeqDom} {p : ℕ} {hp : p ≤ S.k}
    (c : LBond (fullSeq S p hp)) : c.scale = p := by
  obtain ⟨⟨i, y, μ⟩, -, -, h₁, h₂, -⟩ := c
  change i = p
  change y ∈ (if i ≤ p then univ else ∅) ∨ _ ∈ (if i ≤ p then univ else ∅) at h₁
  change y ∉ (if i + 1 ≤ p then univ else ∅) at h₂
  split_ifs at h₁ h₂ <;> simp_all
  omega

/-- **`FixesDetermining` on `fullSeq S p`**: a function of the fine sites fixes the determining set
if and only if it is `1` at the points of `T^{(p)}`. -/
theorem fixesDetermining_fullSeq_iff (u : Site (SequenceAverages.N0 S) → GLN) :
    FixesDetermining (fullSeq S p hp) u ↔ ∀ y ∈ S.TL p, u (crd S 0 y) = 1 := by
  refine ⟨fun hu y hy ↦ hu.apply_crd_zero_eq_one (q := (p, y))
    ((mem_detSet_fullSeq_iff S hp).2 ⟨rfl, hy⟩), fun hu ⟨⟨i, y⟩, hq⟩ ↦ ?_⟩
  obtain ⟨hi, hy⟩ := (mem_detSet_fullSeq_iff S hp).1 hq
  change i = p at hi
  subst hi
  have h := hu y hy
  rwa [← RetainedGauge.ups_crd S hp hy] at h

/-- **`FixesDetermining` on the minimal sequence of the torus is `FixesDetermining` on
`fullSeq`**: the two sequences have the same domains (`zone_univ_Ω_eq`), hence the same
determining set. -/
theorem fixesDetermining_zoneT_univ_iff [NeZero N] {G : GaugeGroup N} {hG : G.LieInput}
    (Q : PairSetting hG S) (u : Site (SequenceAverages.N0 S) → GLN) :
    FixesDetermining (zoneT S Q univ p hp) u ↔ FixesDetermining (fullSeq S p hp) u := by
  have hdet : (zoneT S Q univ p hp).detSet = (fullSeq S p hp).detSet := by
    ext ⟨i, y⟩
    change (i ≤ S.k ∧ (y ∈ _ ∧ y ∈ S.TL i) ∧ y ∉ _) ↔ (i ≤ S.k ∧ (y ∈ _ ∧ y ∈ S.TL i) ∧ y ∉ _)
    rw [zone_univ_Ω_eq S Q hp, zone_univ_Ω_eq S Q hp]
    exact Iff.rfl
  exact ⟨fun hu ⟨q, hq⟩ ↦ hu ⟨q, hdet ▸ hq⟩, fun hu ⟨q, hq⟩ ↦ hu ⟨q, hdet.symm ▸ hq⟩⟩

/-- **A transformation which fixes the determining set fixes the data of `fullSeq`** (Core, the
step "`u ∈ 𝒢_𝐁`, for which `V^u = V`" of the proof of `lem:problem-covariance`, on the sequence
`Ω_1 = ⋯ = Ω_p = 𝕋`): both ends of every bond of the layers are points of `T^{(p)}`
(`LBond.scale_fullSeq`), where the transformation is `1`. -/
theorem gaugeLayerData_fullSeq_eq_self (V : LBond (fullSeq S p hp) → GLN)
    {u : Site (SequenceAverages.N0 S) → GLN} (hu : FixesDetermining (fullSeq S p hp) u) :
    gaugeLayerData (fullSeq S p hp) V u = V := by
  rw [fixesDetermining_fullSeq_iff] at hu
  funext c
  have hc := c.scale_fullSeq
  have hy : c.val.2.1 ∈ (fullSeq S p hp).TL c.scale := c.property.2.1
  have hz : (fullSeq S p hp).bend c.scale c.val.2.1 c.val.2.2 ∈ S.TL p :=
    Eq.mp (congrArg (_ ∈ S.TL ·) hc) ((fullSeq S p hp).bend_mem hy c.val.2.2)
  rw [hc] at hy
  simp only [gaugeLayerData]
  change u (crd S 0 _) * V c * (u (crd S 0 _))⁻¹ = V c
  rw [hu _ hy, hu _ hz, one_mul, inv_one, mul_one]

end RetainedSmallField

/-! ### Our torus sequence -/

namespace WilsonLoop.DomainSeq

variable {S : Scales} {e : ℕ} {he : e ≤ S.mT} {R : ℕ}

/-- **The layer `Γ_p` of the torus sequence of the order `p` is `T^{(p)}`**. -/
@[simp]
theorem torus_layer_self {p : ℕ} (hp : p ≤ S.k) :
    (torus S e he R p hp).layer p hp = Finset.univ := by
  refine Finset.eq_univ_of_forall fun y ↦ ?_
  rw [mem_layer, torus_Ω_of_le le_rfl, torus_Ω_of_lt (Nat.lt_succ_self _)]
  simp

/-- **The torus sequence of the order `p` has no layer `Γ_i`, `i ≠ p`.** -/
theorem torus_layer_of_ne {p : ℕ} {hp : p ≤ S.k} {i : ℕ} (hi : i ≤ S.k) (h : i ≠ p) :
    (torus S e he R p hp).layer i hi = ∅ := by
  refine Finset.eq_empty_of_forall_notMem fun y hy ↦ ?_
  rw [mem_layer, torus_Ω, torus_Ω] at hy
  split_ifs at hy <;> simp_all
  omega

/-- **`𝒢_𝐁` of the torus sequence of the order `p`** (Core `def:regular-fields`): the gauge
transformations equal to `1` at the centres of the cells of `T^{(p)}`, the points of its only
layer `Γ_p`. -/
theorem mem_torus_detGauges_iff {G : GaugeGroup N} {p : ℕ} {hp : p ≤ S.k}
    {u : GaugeTransform G.carrier S.size} :
    u ∈ (torus S e he R p hp).detGauges G ↔ ∀ c, u ((S.cells p hp).centre c) = 1 := by
  refine ⟨fun hu c ↦ hu p hp c (by simp), fun hu i hi c hc ↦ ?_⟩
  obtain rfl | h := eq_or_ne i p
  · exact hu c
  · simp [torus_layer_of_ne hi h] at hc

variable [NeZero R] (D : DomainSeq S e he R)

/-- **Upstream's fine site of a point of the torus** `x a₀` (`crd 0`) is the site `x`, transported
to upstream's fine lattice. -/
theorem crd_zero_emb (x : Site S.size) : crd D.toSeqDom 0 (S.emb x) = x.cast D.size_eq_N0 := by
  have h := SequenceAverages.crd_zero_emb D.toSeqDom (x.cast D.size_eq_N0)
  rwa [emb_cast] at h

/-- **The points of `T^{(p)}` are the centres of the cells of `T^{(p)}`**, read on the fine
sites: a property holds at upstream's fine sites `crd 0 y` of the points `y` of `T^{(p)}` if and
only if it holds at the centres of the cells of `T^{(p)}`, transported to upstream's fine
lattice. -/
theorem forall_mem_TL_crd_zero_iff {p : ℕ} (hp : p ≤ S.k)
    (P : Site (SequenceAverages.N0 D.toSeqDom) → Prop) :
    (∀ y ∈ D.toSeqDom.TL p, P (crd D.toSeqDom 0 y)) ↔
      ∀ c, P (((S.cells p hp).centre c).cast D.size_eq_N0) := by
  refine ⟨fun h c ↦ ?_, fun h y hy ↦ ?_⟩
  · rw [← D.crd_zero_emb]
    exact h _ (Scales.emb_mem_T_iff.2 (CubeGrid.inLat_centre rfl _))
  · rw [← D.emb_centre_crd hp hy, D.crd_zero_emb]
    exact h _

end WilsonLoop.DomainSeq

end CoreLean
