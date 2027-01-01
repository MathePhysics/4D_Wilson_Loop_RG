module

public import CoreLean.WilsonLoop.Core.LocalCubeMargin
import CoreLean.GWB2c
import CoreLean.WilsonLoop.Core.LayerRegion
import CoreLean.WilsonLoop.Core.SmallOnTransports

/-!
# Wide Dirichlet domains and small fields on the local cubes of two runs

## Main definitions

* `WilsonLoop.IsSmallNear`: the Dirichlet domain is wide for the sequence, and the field is small
  within two spacings of the largest layer around the domain.

## Main statements

* `WalkLocal.dist_ef_le_of_dinf_le`: lattice steps against the distance on the torus.
* `Lattices.SeqDom.IsLocalShift.dir_wide`: run A's Dirichlet domain is wide if the separation of
  the sequence is at least five spacings of `T^{(1)}`.
* `WalkLocal.cubeSpec_wide`: the Dirichlet ball of a local sequence is wide, for any
  centre and scale.
* `onLocalCubes_isSmallNear`: on the local cubes both runs satisfy `IsSmallNear`.

## Implementation notes

`IsSmallNear` says nothing about the field away from the domain. The scale `j` of smallness is at
most one below the largest layer. A larger `j` asks for a smaller field on a larger region.

The two domains are wide for different reasons. That of run A is a union of cells, separated from
the next domain of its sequence by more than `L ^ e` fine spacings. That of run B is a ball, whose
radius exceeds the next one by `2 L ^ e` fine spacings. `cubeSpec_wide` also covers a cube of
scale zero, where the gap is a side of the walk grid.

## References

Supplement `def:two-local-sequences`(ii), (iii), Core `def:dirichlet-domain`(iii),
`def:walk-cubes`, `lem:cube-small-field`.
-/

public section

noncomputable section

open scoped Matrix.Norms.L2Operator

namespace CoreLean

open Lattices MultiscaleAverages SequenceOperators WalkLocal SFBounds

/-- Sites at most `n` lattice steps apart have distance at most `n a₀` on the torus
(Core `def:lattices`). -/
theorem WalkLocal.dist_ef_le_of_dinf_le {S : SeqDom} {x y : Site (SequenceAverages.N0 S)} {n : ℕ}
    (h : Blocks.dinf x y ≤ n) : dist (S.ef x) (S.ef y) ≤ n * sp S.L S.k 0 :=
  RetainedVariational.dist_ef_le_mul_sp_iff.2 (by simpa using h)

/-- Run A's Dirichlet domain is wide (Core `def:dirichlet-domain`(iii)) as soon as the separation
of the sequence is at least five spacings of `T^{(1)}`, since it contains the neighbourhood of
this width of the next domain ([WL] `eq:shared-shells`). -/
theorem Lattices.SeqDom.IsLocalShift.dir_wide {S : SeqDom} (s : S.IsLocalShift)
    (hR : 5 * S.L ≤ S.R * S.L ^ S.mM) : WideDom S s.dir := by
  intro x y hy hxy
  rcases Nat.eq_zero_or_pos S.k with hk | hk
  · rw [S.Ω_top 1 (by omega)] at hy
    exact hy.elim
  by_contra hx
  have hsep := s.sep hk ⟨S.ef x, hx⟩ ⟨S.ef y, hy⟩
  exact hsep.not_ge ((setDist_le (show S.ef x ∈ s.Eᶜ from hx) hy).trans
    (dist_ef_le_of_dinf_le (hxy.trans hR)))

namespace WalkLocal

variable (S : SeqDom) {e m b : ℕ} (hme : m + 1 ≤ e) (heM : e + 1 ≤ S.mM)
  {j : ℕ} (hj : j ≤ S.k) (c : Tor (ellT S.L S.mT))

/-- The first domain of a local sequence lies five spacings of `T^{(1)}` inside the Dirichlet
ball (Core `eq:local-sequence`). For a cube of scale zero the gap of the radii is a grid side. -/
private theorem dist_add_le_cubeSpec_ρ_zero (he : 2 ≤ e) {w : Tor (ellT S.L S.mT)}
    (hw : w ∈ (cubeSpec S e m b hme heM j hj c).Ωl 1) :
    dist w c + (5 * S.L : ℕ) * sp S.L S.k 0 ≤ (cubeSpec S e m b hme heM j hj c).ρ 0 := by
  have h₀ := (Lattices.sp_pos (k := S.k) S.Lpos 0).le
  have hL := S.three_le_L
  rcases Nat.eq_zero_or_pos j with rfl | hj₀
  · let D := cubeSpec S e m b hme heM 0 hj c
    have hwc : dist w c ≤ (4 + b : ℝ) * sM S 0 :=
      (D.tgt_succ.subset (D.Ωl_subset_tgt one_ne_zero hw)).1
    have hM : 5 * S.L ≤ S.L ^ S.mM := calc
      5 * S.L ≤ S.L ^ 3 := by nlinarith [Nat.mul_le_mul hL hL]
      _ ≤ S.L ^ S.mM := Nat.pow_le_pow_right S.Lpos (by omega)
    have hgap : ((5 * S.L : ℕ) : ℝ) * sp S.L S.k 0 ≤ sM S 0 :=
      mul_le_mul_of_nonneg_right (by exact_mod_cast hM) h₀
    have hρ : (cubeSpec S e m b hme heM 0 hj c).ρ 0 = (5 + b : ℝ) * sM S 0 := by simp [cubeSpec]
    rw [hρ]
    linarith
  · let D := cubeSpec S e m b hme heM j hj c
    have hwc : dist w c ≤ D.ρ 1 :=
      D.tgt_subset_closedBall (show 1 ≤ D.j from hj₀) (D.Ωl_subset_tgt one_ne_zero hw)
    have hgap : ((5 * S.L : ℕ) : ℝ) ≤ 2 * (S.L : ℝ) ^ e := by
      have h₂ := Nat.pow_le_pow_right S.Lpos he
      exact_mod_cast (by nlinarith : 5 * S.L ≤ 2 * S.L ^ e)
    rw [← cubeSpec_ρ_one_add S hme heM hj c hj₀]
    exact add_le_add hwc (mul_le_mul_of_nonneg_right hgap h₀)

/-- The Dirichlet ball of a local sequence is wide, for any centre and scale
(Core `lem:cube-small-field`(ii); `cubeDir_wide` is the case of a cube of the walks). -/
theorem cubeSpec_wide (he : 2 ≤ e) :
    WideDom (cubeSpec S e m b hme heM j hj c).toSeqDom
      (S.ef ⁻¹' (cubeSpec S e m b hme heM j hj c).tgt 0) := by
  intro (x : Site (SequenceAverages.N0 S)) (y : Site (SequenceAverages.N0 S)) hy
    (hxy : Blocks.dinf x y ≤ 5 * S.L)
  change S.ef x ∈ (cubeSpec S e m b hme heM j hj c).tgt 0
  rw [LocalSpec.tgt_zero_eq_closedBall, Metric.mem_closedBall]
  exact (dist_triangle (S.ef x) (S.ef y) c).trans <| (add_comm _ _).trans_le <|
    (add_le_add_right (dist_ef_le_of_dinf_le hxy) _).trans
      (dist_add_le_cubeSpec_ρ_zero S hme heM hj c he hy)

/-- Two spacings of the last possible layer `j + 1` around the sites within one step of the
Dirichlet ball stay in the sixth further enlargement of the cube
(Supplement `def:two-local-sequences`(iii)). -/
theorem mem_tcube_of_mem_nearD {x z : Site (SequenceAverages.N0 S)}
    (hx : x ∈ nearD S (S.ef ⁻¹' (cubeSpec S e m b hme heM j hj c).tgt 0))
    (hz : dist (S.ef z) (S.ef x) ≤ 2 * sp S.L S.k (j + 1)) : z ∈ tcube S j c (b + 6) := by
  obtain ⟨y, hy, hxy⟩ := hx
  refine mem_tcube_of_dist_le S hme heM hj c y z hy ?_
  have hsp := Lattices.sp_pos (k := S.k) S.Lpos j
  have hxy' : dist (S.ef x) (S.ef y) ≤ sp S.L S.k j := by
    have h := dist_ef_le_of_dinf_le hxy
    rw [Nat.cast_one, one_mul] at h
    exact h.trans (S.sp_mono (Nat.zero_le j))
  have hM : 2 * (S.L : ℝ) + 1 ≤ ((S.L ^ S.mM : ℕ) : ℝ) := by
    have h₂ := Nat.pow_le_pow_right S.Lpos (by omega : 2 ≤ S.mM)
    have h₃ := S.three_le_L
    exact_mod_cast (by nlinarith : 2 * S.L + 1 ≤ S.L ^ S.mM)
  rw [SeqDom.sp_succ] at hz
  calc dist (S.ef z) (S.ef y) ≤ 2 * (S.L * sp S.L S.k j) + sp S.L S.k j :=
        (dist_triangle _ _ _).trans (add_le_add hz hxy')
    _ = (2 * (S.L : ℝ) + 1) * sp S.L S.k j := by ring
    _ ≤ sM S j := mul_le_mul_of_nonneg_right hM hsp.le

end WalkLocal

namespace WilsonLoop

variable {N : ℕ}

/-- **Small fields near a wide Dirichlet domain.** The domain of the fine sites in `Ω` contains
the `5L`-neighbourhood of the first domain of the sequence (Core `def:dirichlet-domain`(iii)). At
a scale `j` with no layer above `j + 1`, the field is small with the number `α` in the sense of
Core `def:walk-cubes`(iv) on a set that contains the sites within two spacings of `T^{(j+1)}` of
the domain and of its neighbours. These are the hypotheses on the domain and the field of one run
in Supplement `def:two-local-sequences`(ii), (iii). The field is arbitrary elsewhere. -/
structure IsSmallNear (S : SeqDom) (G : GaugeGroup N) (V : Config N (SequenceAverages.N0 S))
    (Ω : Set (Tor (ellT S.L S.mT))) (α : ℝ) : Prop where
  /-- The Dirichlet domain is wide. -/
  wide : WideDom S (S.ef ⁻¹' Ω)
  /-- The field is small within two spacings of the largest layer around the domain. -/
  small : ∃ j Q, SmallOn G S j Q V α 0 ∧ (∀ x, S.toDomSeq.sc x ≤ j + 1) ∧
    ∀ x ∈ nearD S (S.ef ⁻¹' Ω), ∀ z, dist (S.ef z) (S.ef x) ≤ 2 * sp S.L S.k (j + 1) → z ∈ Q

/-- The smallness of Supplement `def:two-local-sequences`(iii) persists under larger bounds. -/
theorem IsSmallNear.mono {S : SeqDom} {G : GaugeGroup N} {V : Config N (SequenceAverages.N0 S)}
    {Ω : Set (Tor (ellT S.L S.mT))} {α α' : ℝ} (h : IsSmallNear S G V Ω α) (hα : α ≤ α') :
    IsSmallNear S G V Ω α' := by
  obtain ⟨j, Q, hs, hj, hQ⟩ := h.small
  exact ⟨h.wide, j, Q, hs.le_params hα le_rfl, hj, hQ⟩

/-- The trivial field is small near every wide domain (Core `def:walk-cubes`(iv)). -/
theorem isSmallNear_one {S : SeqDom} (G : GaugeGroup N) {Ω : Set (Tor (ellT S.L S.mT))} {α : ℝ}
    (hW : WideDom S (S.ef ⁻¹' Ω)) (hα : 0 ≤ α) : IsSmallNear S G 1 Ω α :=
  ⟨hW, S.k, Set.univ, smallOn_one G S _ _ hα, fun x ↦ (S.toDomSeq.sc_le x).trans (Nat.le_succ _),
    fun _ _ _ _ ↦ Set.mem_univ _⟩

end WilsonLoop

open WilsonLoop

namespace Lattices.SeqDom.IsLocalShift

variable {N : ℕ} {S : SeqDom} (s : S.IsLocalShift) (b : ℕ) {e m : ℕ} (hme : m + 1 ≤ e)
  (heM : e + 1 ≤ S.mM) {j : ℕ} (hj : j ≤ S.k) (c : Tor (ellT S.L S.mT)) (hj₀ : 0 < j)

local notation "B" => s.cubeShift b hme heM hj c hj₀
local notation "LA" => cubeSpec S e m b hme heM j hj c
local notation "LB" => cubeSpec s.fine e m b hme heM (j + 1) (Nat.succ_le_succ hj) c

/-- Run A on a local cube (Supplement `def:two-local-sequences`(ii), (iii)): its Dirichlet domain
is wide, and a field small on the cube enlarged by `b + 9` layers is small near it. -/
theorem cubeShift_isSmallNear_coarse {G : GaugeGroup N} {V : Config N (SequenceAverages.N0 S)}
    {α : ℝ} (hL : 5 ≤ S.L) (he : 2 ≤ e) (hV : SmallOn G S j (tcube S j c (b + 9)) V α 0) :
    IsSmallNear (LA).toSeqDom G V (B).E α where
  wide := by
    refine (B).dir_wide ?_
    change 5 * S.L ≤ S.L ^ (e - m) * S.L ^ m
    rw [← pow_add, Nat.sub_add_cancel (by omega)]
    calc 5 * S.L ≤ S.L ^ 2 := by nlinarith
      _ ≤ S.L ^ e := Nat.pow_le_pow_right S.Lpos he
  small := by
    refine ⟨j, _, hV, (LA).sc_le_succ, fun x ⟨y, hy, hxy⟩ z hz ↦ ?_⟩
    exact tcube_mono S j c (by omega) (mem_tcube_of_mem_nearD S hme heM hj c
      ⟨y, s.cubeShift_E_subset b hme heM hj c hj₀ hy, hxy⟩ hz)

/-- Run B on a local cube (Supplement `def:two-local-sequences`(ii), (iii)): its Dirichlet ball is
wide, and a field small on the cube enlarged by `b + 9` layers is small near it. -/
theorem cubeShift_isSmallNear_fine {G : GaugeGroup N}
    {U : Config N (SequenceAverages.N0 s.fine)} {α : ℝ} (he : 2 ≤ e)
    (hU : SmallOn G s.fine (j + 1) (tcube s.fine (j + 1) c (b + 9)) U α 0) :
    IsSmallNear (B).fine G U ((LB).tgt 0) α where
  wide := cubeSpec_wide s.fine hme heM (Nat.succ_le_succ hj) c he
  small := ⟨j + 1, _, hU, s.cubeShift_sc_le b hme heM hj c hj₀, fun _ hx _ hz ↦
    tcube_mono s.fine (j + 1) c (by omega)
      (mem_tcube_of_mem_nearD s.fine hme heM (Nat.succ_le_succ hj) c hx hz)⟩

end Lattices.SeqDom.IsLocalShift

namespace WilsonLoop

/-- On the local cubes of Supplement `def:two-local-sequences` the Dirichlet domains of both runs
are wide and the two fields are small near them, with the number `α` of the cubes. This holds for
every enlargement `b` and needs only `L ≥ 5` and `e ≥ 2`. The Dirichlet domain of run B is given
by a subset of the torus, as `IsSmallNear` requires. That of run A is the preimage of `t.E`. -/
theorem onLocalCubes_isSmallNear {N : ℕ} (G : GaugeGroup N) (L : ℕ) (hL : 5 ≤ L) (α δ : ℝ) :
    OnLocalCubes G L 0 2 0 α δ fun {T} _ t U D ↦
      (∃ Ω, D = t.fine.ef ⁻¹' Ω ∧ IsSmallNear t.fine G U Ω α) ∧
      (T.ef ⁻¹' t.E = t.dir ∧
        IsSmallNear T G (firstAverage (fun _ ↦ True) (fun W ↦ LogM W.val) U) t.E α) := by
  intro S hSL s e m b hme heM j hj hj₀ c U _ he _ _ _ _ hU hV
  exact ⟨⟨_, rfl, s.cubeShift_isSmallNear_fine b hme heM hj c hj₀ he hU⟩, rfl,
    s.cubeShift_isSmallNear_coarse b hme heM hj c hj₀ (hL.trans_eq hSL.symm) he hV⟩

end WilsonLoop

end CoreLean
