module

public import CoreLean.WilsonLoop.Core.GaugeIdentityComponent
public import CoreLean.WilsonLoop.Core.LocalCubeWide
import CoreLean.CubeRepCharts

/-!
# The estimates of one run, from a regular exponential field to a small field near the domain

## Main definitions

* `RunEstimate`: a statement about a sequence, a gauge group, a configuration and a Dirichlet
  domain.
* `layerNbhd`: the sites within two spacings of the largest layer around a Dirichlet domain.
* `IsLocalCovariant`: an estimate that does not see the block size of the sequence, sees the
  group only through `𝔤^c`, is gauge covariant and depends on the field near the domain only.

## Main statements

* `IsSmallNear.exists_regField_gauge`: near the domain a small field is the gauge transform of
  `e^{iB}` with `B` regular on the whole torus.
* `D0_eq_of_eqOn_nearD`: the difference of a function supported in a Dirichlet domain reads the
  configuration only next to the domain.
* `exists_forall_isLocalCovariant_of_isSmallNear`: a local and covariant estimate which holds at
  `e^{iB}` for every regular `B` with values in `𝔤^c`, for the identity component of the group and
  a large separation, holds at every field which is small near a wide domain.

## Implementation notes

The thresholds depend on the group, on `L` and on the thresholds at the regular fields, but not on
the estimate. An estimate with a constant that depends on a further parameter, such as a Hölder
exponent, therefore has one smallness condition for all values of the parameter.

The estimate is applied in the following order: the sequence is refined without changing its
domains, which gives the separation; the field is written as a gauge transform of a regular
exponential field; the estimate at this field for the identity component is the estimate for the
group; it passes to the gauge transform by covariance, and to the given field by locality. The
covariance precedes the locality since the conditions on the averages hold for the regular field on
the whole torus, and for the given field only near the domain.

## References

Supplement `prop:data-operators`, “The bounds of one run”, Core `thm:propagators`(iii) and
`lem:cube-small-field`.
-/

public section

noncomputable section

open scoped Matrix.Norms.L2Operator

namespace CoreLean.WilsonLoop

open Lattices SeqDom SequenceAverages SequenceIndex SequenceOperators SmallFieldBlocks SFBox
  SFBounds WalkLocal

variable {N : ℕ}

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "logM" => fun W : (Matrix (Fin N) (Fin N) ℂ)ˣ ↦ LogM (W : Matrix (Fin N) (Fin N) ℂ)
local notation "Fine[" T "]" => Site (SequenceAverages.N0 T)

/-! ### The neighbourhood of a Dirichlet domain -/

/-- The sites within two spacings of the largest layer of a Dirichlet domain and of its
neighbours. It is contained in the region where `IsSmallNear` controls the field
(Supplement `def:two-local-sequences`(iii)). -/
def layerNbhd (S : SeqDom) (D : Set Fine[S]) : Set Fine[S] :=
  {z | ∃ x ∈ nearD S D, ∃ y, dist (S.ef z) (S.ef x) ≤ 2 * sp S.L S.k (S.toDomSeq.sc y)}

section Neighbourhood

variable {S : SeqDom} {D : Set Fine[S]} {x : Fine[S]}

/-- Membership in the neighbourhood of `def:two-local-sequences`(iii). -/
theorem mem_layerNbhd_iff : x ∈ layerNbhd S D ↔
    ∃ y ∈ nearD S D, ∃ z, dist (S.ef x) (S.ef y) ≤ 2 * sp S.L S.k (S.toDomSeq.sc z) := Iff.rfl

/-- A set that contains the sites within two spacings of `T^{(j+1)}` of the domain contains its
neighbourhood, if no layer lies above `j + 1` (Supplement `def:two-local-sequences`(iii)). -/
theorem layerNbhd_subset_of_dist_le {j : ℕ} {Q : Set Fine[S]} (hj : ∀ x, S.toDomSeq.sc x ≤ j + 1)
    (hQ : ∀ x ∈ nearD S D, ∀ z, dist (S.ef z) (S.ef x) ≤ 2 * sp S.L S.k (j + 1) → z ∈ Q) :
    layerNbhd S D ⊆ Q := fun z ⟨x, hx, y, hy⟩ ↦
  hQ x hx z (hy.trans (mul_le_mul_of_nonneg_left (S.sp_mono (hj y)) two_pos.le))

/-- The neighbourhood of a Dirichlet domain does not see the block size of the sequence. -/
theorem layerNbhd_retainedBaseReblock {m : ℕ} (hm : m ≤ S.mM) (hc : RetainedBaseCells S m)
    (D : Set Fine[S]) :
    layerNbhd (WalkLocal.retainedBaseReblock S m hm hc) D = layerNbhd S D := by
  unfold layerNbhd
  rw [sc_toDomSeq_retainedBaseReblock]
  rfl

/-- The neighbourhood of `def:two-local-sequences`(iii) contains the sites next to the domain. -/
theorem nearD_subset_layerNbhd : nearD S D ⊆ layerNbhd S D := fun x hx ↦
  ⟨x, hx, x, by rw [dist_self]; exact mul_nonneg two_pos.le (Lattices.sp_pos S.Lpos _).le⟩

/-- The neighbourhood of `def:two-local-sequences`(iii) contains both ends of every bond that
starts next to the domain. -/
theorem add_unit_mem_layerNbhd (hx : x ∈ nearD S D) (μ : Fin 4) :
    x + unit _ μ ∈ layerNbhd S D := by
  refine ⟨x, hx, x, ?_⟩
  have h := dist_ef_le_of_dinf_le (S := S) (dinf_add_unit x μ)
  rw [Nat.cast_one, one_mul] at h
  have h₀ := Lattices.sp_pos (k := S.k) S.Lpos 0
  linarith only [h, h₀, S.sp_mono (Nat.zero_le (S.toDomSeq.sc x))]

/-! ### Differences of functions supported in the domain -/

variable {V W : Config N (SequenceAverages.N0 S)} {u : Form0 N (SequenceAverages.N0 S)}

/-- The difference of a function supported in a Dirichlet domain vanishes at the sites which are
not next to the domain (Core `def:differences`). -/
theorem D0_eq_zero_of_notMem_nearD (a : ℂ) (hu : ∀ x ∉ D, u x = 0) (μ : Fin 4) {x : Fine[S]}
    (hx : x ∉ nearD S D) : D0 a V u μ x = 0 := by
  have h₀ : u x = 0 := hu x fun h ↦ hx (mem_nearD_of_mem h)
  have h₁ : u (x + unit _ μ) = 0 := hu _ fun h ↦ hx
    ⟨_, h, by rw [Blocks.dinf_comm]; exact dinf_add_unit x μ⟩
  simp [D0, Dfw, h₀, h₁, Ad]

/-- The difference of a function supported in a Dirichlet domain reads the configuration on the
bonds that start next to the domain (Core `def:differences`). -/
theorem D0_eq_of_eqOn_nearD (a : ℂ) (he : ∀ μ x, x ∈ nearD S D → V μ x = W μ x)
    (hu : ∀ x ∉ D, u x = 0) : D0 a V u = D0 a W u := by
  funext μ x
  by_cases hx : x ∈ nearD S D
  · simp only [D0, Dfw, he μ x hx]
  · rw [D0_eq_zero_of_notMem_nearD a hu μ hx, D0_eq_zero_of_notMem_nearD a hu μ hx]

end Neighbourhood

/-! ### The averages near a wide domain -/

/-- Both averages of a sequence depend on the field only on the bonds of a wide domain, as soon as
the base cells have at least two scales (Core `lem:cube-small-field`(iii)). -/
theorem averages_eq_of_agree {S : SeqDom} {D : Set Fine[S]} {V W : Config N (SequenceAverages.N0 S)}
    (hm : 2 ≤ S.mM) (hR : 2 * S.L ≤ S.R) (hD : WideDom S D)
    (h : ∀ μ x, x ∈ D → x + unit _ μ ∈ D → V μ x = W μ x) :
    Qpseq S (fun _ ↦ True) logM V = Qpseq S (fun _ ↦ True) logM W ∧
      Qseq S (fun _ ↦ True) logM V = Qseq S (fun _ ↦ True) logM W := by
  have hn := RetainedSmallField.level_size_all S (hm.trans S.mM_le)
  have hRM : 2 * (S.L : ℝ) ≤ ((S.R * S.L ^ S.mM : ℕ) : ℝ) := by
    exact_mod_cast hR.trans (Nat.le_mul_of_pos_right _ (pow_pos S.Lpos _))
  have hΩ (x : Fine[S]) (hx : S.ef x ∈ S.Ω 1) : x ∈ D := (hD.hwide x hx).1
  exact ⟨Qpseq_local' hRM hn hΩ hD h, Qseq_local' hRM hn hΩ hD h⟩

/-- Both averages at `e^{iB}` and at its truncation to a wide domain are the same
(Core `lem:cube-small-field`(iii)). -/
theorem averages_cfgX_truncD {S : SeqDom} {D : Set Fine[S]} (hm : 2 ≤ S.mM) (hR : 2 * S.L ≤ S.R)
    (hD : WideDom S D) (B : Form1 N (SequenceAverages.N0 S)) :
    Qpseq S (fun _ ↦ True) logM (cfgX B) = Qpseq S (fun _ ↦ True) logM (cfgX (truncD S D B)) ∧
      Qseq S (fun _ ↦ True) logM (cfgX B) = Qseq S (fun _ ↦ True) logM (cfgX (truncD S D B)) :=
  averages_eq_of_agree hm hR hD fun _ _ hx _ ↦
    (cfgX_agree (truncD_of_mem (mem_nearD_of_mem hx))).symm

/-! ### Regular fields -/

/-- A field that is regular on the torus is regular on every set for the covariant differences at
the trivial field (Core `thm:small-field`). -/
theorem _root_.CoreLean.SFBox.SeqDomBox.RegField.regCovFieldOn_oneC {S : SeqDom}
    {B : Form1 N (SequenceAverages.N0 S)} {α : ℝ} (h : SeqDomBox.RegField S B α)
    (E : Set Fine[S]) : RegCovFieldOn S E RelativeAverage.oneC B α := by
  have hL := SeqDomBox.L_pos' S
  constructor
  · intro i μ x _ hi hi'
    have := h.hA i x μ hi hi'
    rwa [← div_eq_mul_inv, le_div_iff₀ (by positivity), mul_comm] at this
  · intro i μ ν x _ _ hi hi' _ _
    have := h.hdA i x ν μ hi hi'
    rw [← div_eq_mul_inv, le_div_iff₀ (by positivity), mul_comm, Nat.mul_comm 2 i, pow_mul] at this
    rwa [RelativeAverage.oneC, Ad_one]

variable {S : SeqDom} {G : GaugeGroup N} {V : Config N (SequenceAverages.N0 S)}
  {Ω : Set (Tor (ellT S.L S.mT))} {α : ℝ}

/-- Reblocking preserves the hypotheses of one run in Supplement `prop:data-operators`. -/
theorem IsSmallNear.retainedBaseReblock (h : IsSmallNear S G V Ω α)
    {m : ℕ} (hm : m ≤ S.mM) (hc : RetainedBaseCells S m) :
    IsSmallNear (WalkLocal.retainedBaseReblock S m hm hc) G V Ω α := by
  obtain ⟨j, Q, hs, hj, hQ⟩ := h.small
  refine ⟨h.wide, j, Q, hs, ?_, hQ⟩
  rw [sc_toDomSeq_retainedBaseReblock]
  exact hj

section Gauge

variable [NeZero N]

/-- The local gauge of Core `lem:cube-small-field`(i), cut off away from the domain. On the bonds
of `layerNbhd` the field is the gauge transform of `e^{iB}`, and `B` is regular on the whole torus.
The difference estimate uses the smallness at scale `j` even on the layer `j + 1`. -/
theorem IsSmallNear.exists_regField_gauge (h : IsSmallNear S G V Ω α) (hG : G.LieInput)
    (hα : 0 ≤ α) (ha : α ≤ 1 / 32) :
    ∃ (B : Form1 N (SequenceAverages.N0 S)) (u : Fine[S] → Matˣ),
      (∀ x, u x ∈ G.carrier) ∧ (∀ μ x, B μ x ∈ G.lieC) ∧
      (∀ μ x, x ∈ layerNbhd S (S.ef ⁻¹' Ω) → x + unit _ μ ∈ layerNbhd S (S.ef ⁻¹' Ω) →
        V μ x = (cfgX B).gauge u μ x) ∧
      SeqDomBox.RegField S B (18 * (S.L : ℝ) ^ 2 * α) := by
  classical
  obtain ⟨j, Q, hs, hj, hQ⟩ := h.small
  obtain ⟨A, u, hu, hA, he, hv, hd⟩ :=
    small_field_B G hG hα le_rfl (by rwa [add_zero]) hs
  simp only [add_zero] at hv hd
  let E := layerNbhd S (S.ef ⁻¹' Ω)
  have hE (z : Fine[S]) (hz : z ∈ E) : z ∈ Q := layerNbhd_subset_of_dist_le hj hQ hz
  have hL : (1 : ℝ) ≤ S.L := by exact_mod_cast S.Lpos
  have hpow (x : Fine[S]) (i : ℕ) (hi : S.ef x ∈ S.Ω i) :
      (S.L : ℝ) ^ i ≤ (S.L : ℝ) ^ j * S.L := by
    rw [← pow_succ]
    exact pow_le_pow_right₀ hL (((S.toDomSeq.mem_iff x i).mp hi).trans (hj x))
  have val (i μ x) (hx : x ∈ E) (hx' : x + unit _ μ ∈ E) (hi : S.ef x ∈ S.Ω i) :
      (S.L : ℝ) ^ i * ‖A μ x‖ ≤ 18 * (S.L : ℝ) ^ 2 * α := by
    calc
      _ ≤ ((S.L : ℝ) ^ j * S.L) * ‖A μ x‖ :=
        mul_le_mul_of_nonneg_right (hpow x i hi) (norm_nonneg _)
      _ = (S.L : ℝ) * ((S.L : ℝ) ^ j * ‖A μ x‖) := by ring
      _ ≤ (S.L : ℝ) * (9 * α) :=
        mul_le_mul_of_nonneg_left (hv μ x (hE _ hx) (hE _ hx')) (by positivity)
      _ ≤ _ := by
        rw [← mul_assoc]
        exact mul_le_mul_of_nonneg_right (by nlinarith only [hL]) hα
  let B : Form1 N (SequenceAverages.N0 S) := fun μ x ↦
    if x ∈ E ∧ x + unit _ μ ∈ E then A μ x else 0
  have hB (μ x) (hx : x ∈ E) (hx' : x + unit _ μ ∈ E) : B μ x = A μ x := ite_eq_left ⟨hx, hx'⟩
  have hval (i μ x) (hi : S.ef x ∈ S.Ω i) :
      (S.L : ℝ) ^ i * ‖B μ x‖ ≤ 18 * (S.L : ℝ) ^ 2 * α := by
    by_cases hx : x ∈ E ∧ x + unit _ μ ∈ E
    · rw [hB μ x hx.1 hx.2]
      exact val i μ x hx.1 hx.2 hi
    · simp only [B, ite_eq_right hx, norm_zero, mul_zero]
      positivity
  have hdiff (i μ ν x) (hx : x ∈ E ∧ x + unit _ μ ∈ E)
      (hx' : x + unit _ ν ∈ E ∧ x + unit _ ν + unit _ μ ∈ E) (hi : S.ef x ∈ S.Ω i) :
      ((S.L : ℝ) ^ i) ^ 2 * ‖B μ (x + unit _ ν) - B μ x‖ ≤ 18 * (S.L : ℝ) ^ 2 * α := by
    rw [hB _ _ hx.1 hx.2, hB _ _ hx'.1 hx'.2]
    refine (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity)
      (hpow x i hi) 2) (norm_nonneg _)).trans ?_
    rw [mul_pow, mul_right_comm, mul_right_comm 18]
    exact mul_le_mul_of_nonneg_right
      (hd ν μ x (hE _ hx.1) (hE _ hx.2) (hE _ hx'.1) (hE _ hx'.2)) (by positivity)
  refine ⟨B, u, hu, fun μ x ↦ ?_, fun μ x hx hx' ↦ ?_, fun i x μ hi _ ↦ ?_,
    fun i x μ ν hi hi' ↦ ?_⟩
  · by_cases hx : x ∈ E ∧ x + unit _ μ ∈ E
    · rw [hB μ x hx.1 hx.2]
      exact hA μ x
    · simp only [B, ite_eq_right hx]
      exact GaugeGroup.lie_subset_lieC G.zero_mem_lie
  · rw [he μ x (hE _ hx) (hE _ hx')]
    simp only [Config.gauge, cfgX_agree (hB μ x hx hx')]
  · rw [← div_eq_mul_inv, le_div_iff₀ (by positivity), mul_comm]
    exact hval i μ x hi
  · rw [← div_eq_mul_inv, le_div_iff₀ (by positivity), mul_comm, Nat.mul_comm 2 i, pow_mul]
    by_cases hx : (x ∈ E ∧ x + unit _ μ ∈ E) ∧ x + unit _ ν ∈ E ∧ x + unit _ ν + unit _ μ ∈ E
    · exact hdiff i μ ν x hx.1 hx.2 hi
    -- A bond that is cut off starts outside the first domain, where the spacing is one.
    obtain rfl : i = 0 := by
      by_contra hi₀
      have inside (z : Fine[S]) (hz : S.ef z ∈ S.Ω i) (ρ : Fin 4) : z ∈ E ∧ z + unit _ ρ ∈ E := by
        have hz' := mem_nearD_of_mem
          (h.wide.hwide z (S.Ω_anti (Nat.one_le_iff_ne_zero.2 hi₀) hz)).1
        exact ⟨nearD_subset_layerNbhd hz', add_unit_mem_layerNbhd hz' ρ⟩
      exact hx ⟨inside x hi μ, inside _ hi' μ⟩
    have hx₀ := hval 0 μ x hi
    have hx₁ := hval 0 μ _ hi'
    simp only [pow_zero, one_pow, one_mul] at hx₀ hx₁ ⊢
    rcases not_and_or.1 hx with hx | hx
    · simpa only [B, ite_eq_right hx, sub_zero] using hx₁
    · simpa only [B, ite_eq_right hx, zero_sub, norm_neg] using hx₀

/-- The local gauge of Core `lem:cube-small-field`(i) gives the covariant bounds against
the identity and, after truncation, the ordinary bounds on the torus. The difference
estimate uses the smallness at scale `j` even on the layer `j + 1`. -/
theorem IsSmallNear.exists_regular_gauge (h : IsSmallNear S G V Ω α) (hG : G.LieInput)
    (hα : 0 ≤ α) (ha : α ≤ 1 / 32) :
    ∃ (B : Form1 N (SequenceAverages.N0 S)) (u : Fine[S] → Matˣ),
      (∀ x, u x ∈ G.carrier) ∧ (∀ μ x, B μ x ∈ G.lieC) ∧
      (∀ μ x, x ∈ nearD S (S.ef ⁻¹' Ω) →
        V μ x = (cfgX (truncD S (S.ef ⁻¹' Ω) B)).gauge u μ x) ∧
      RegCovFieldOn S (nearD S (S.ef ⁻¹' Ω)) RelativeAverage.oneC B
        (18 * (S.L : ℝ) ^ 2 * α) ∧
      SeqDomBox.RegField S (truncD S (S.ef ⁻¹' Ω) B) (18 * (S.L : ℝ) ^ 2 * α) := by
  obtain ⟨B, u, hu, hB, he, hr⟩ := h.exists_regField_gauge hG hα ha
  refine ⟨B, u, hu, hB, fun μ x hx ↦ ?_, hr.regCovFieldOn_oneC _,
    regField_truncD (fun x hx ↦ (h.wide.hwide x hx).1)
      ⟨fun i x μ _ ↦ hr.hA i x μ, fun i x μ ν _ _ ↦ hr.hdA i x μ ν⟩ (by positivity)⟩
  rw [he μ x (nearD_subset_layerNbhd hx) (add_unit_mem_layerNbhd hx μ)]
  simp only [Config.gauge, cfgX_agree (truncD_of_mem (X := B) (μ := μ) hx)]

end Gauge

/-! ### Local and covariant estimates -/

variable (N) in
/-- A statement about one run: a sequence, a gauge group with its Lie algebra, a configuration on
the fine lattice and a Dirichlet domain. Constants and exponents are fixed beforehand. -/
abbrev RunEstimate : Type :=
  ∀ (S : SeqDom) {G : GaugeGroup N}, G.LieInput → Config N (SequenceAverages.N0 S) →
    Set Fine[S] → Prop

/-- The properties of an estimate of one run on which the proof of Supplement
`prop:data-operators` relies to replace a small field by a regular one. They hold for the bounds of
the operators of Core `def:operators` with a Dirichlet domain. -/
structure IsLocalCovariant (P : RunEstimate N) : Prop where
  /-- The estimate does not depend on the decomposition of the separation `R M`. -/
  of_reblock : ∀ {S : SeqDom} {G : GaugeGroup N} {hG : G.LieInput}
    {V : Config N (SequenceAverages.N0 S)} {D : Set Fine[S]} {m : ℕ} {hm : m ≤ S.mM}
    {hc : RetainedBaseCells S m}, P (WalkLocal.retainedBaseReblock S m hm hc) hG V D → P S hG V D
  /-- The estimate depends on the group only through the complexified Lie algebra. -/
  congr_lieC : ∀ {S : SeqDom} {G G' : GaugeGroup N} {hG : G.LieInput} {hG' : G'.LieInput}
    {V : Config N (SequenceAverages.N0 S)} {D : Set Fine[S]}, G'.lieC = G.lieC →
    P S hG' V D → P S hG V D
  /-- The estimate passes to gauge transforms with values in the group, connected or not, where
  the exponents of both averages are small (Core `thm:propagators`(iii)). -/
  gauge : ∀ {S : SeqDom} {G : GaugeGroup N} {hG : G.LieInput}
    {V : Config N (SequenceAverages.N0 S)} {D : Set Fine[S]} {u : Fine[S] → Matˣ},
    (∀ x, u x ∈ G.carrier) →
    (∀ y : BPt S, SFCov.QGood (hS S) S.mT S.k V y.1.1 (crd S y.1.1 y.1.2)) →
    (∀ c : LBond S, SFCov.QGood1 (hS S) S.mT S.k V c.1.1 c.1.2.2 (crd S c.1.1 c.1.2.1)) →
    P S hG V D → P S hG (V.gauge u) D
  /-- The estimate depends on the field only through the averages and the bonds near the domain
  (Core `lem:cube-small-field`(iii)). -/
  of_agree : ∀ {S : SeqDom} {G : GaugeGroup N} {hG : G.LieInput}
    {V W : Config N (SequenceAverages.N0 S)} {D : Set Fine[S]},
    (∀ μ x, x ∈ layerNbhd S D → x + unit _ μ ∈ layerNbhd S D → V μ x = W μ x) →
    Qpseq S (fun _ ↦ True) logM V = Qpseq S (fun _ ↦ True) logM W →
    Qseq S (fun _ ↦ True) logM V = Qseq S (fun _ ↦ True) logM W →
    P S hG W D → P S hG V D

/-- **Transfer of the estimates of one run** (Supplement `prop:data-operators`, “The bounds of one
run”). Let an estimate be local and covariant, and let it hold for the identity component of a
compact group at every field `e^{iB}` with `B` regular with the number `a` and with values in
`𝔤^c`, for every sequence with `M ≥ L^m` and `R ≥ 21 L` and every wide domain. Then it holds for
the group at every field that is small near a wide domain, with no condition on `R`. The thresholds
`m₀` and `α` do not depend on the estimate. -/
theorem exists_forall_isLocalCovariant_of_isSmallNear [NeZero N] [CompactSpace G.carrier]
    (hG : G.LieInput) (L : ℕ) (hL : 28 ≤ L) (m : ℕ) {a : ℝ} (ha : 0 < a) :
    ∃ (m₀ : ℕ) (α : ℝ), 0 < α ∧ ∀ P : RunEstimate N, IsLocalCovariant P →
      (∀ (h₀ : G.identityComponent.LieInput) (S : SeqDom), S.L = L → m ≤ S.mM → 21 * L ≤ S.R →
        ∀ Ω : Set (Tor (ellT S.L S.mT)), WideDom S (S.ef ⁻¹' Ω) →
        ∀ B : Form1 N (SequenceAverages.N0 S), (∀ μ x, B μ x ∈ G.identityComponent.lieC) →
        SeqDomBox.RegField S B a → P S h₀ (cfgX B) (S.ef ⁻¹' Ω)) →
      ∀ S : SeqDom, S.L = L → m₀ ≤ S.mM → ∀ Ω V, IsSmallNear S G V Ω α →
        P S hG V (S.ef ⁻¹' Ω) := by
  have h₀ := G.lieInput_identityComponent_iff.mpr hG
  have hL₁ : 1 ≤ (L - 1) / 2 := by omega
  obtain ⟨c, hc, hgood⟩ := QGood_torus ((L - 1) / 2) hL₁ G G.isClosed_mats (NeZero.pos N)
  obtain ⟨c', hc', hgood'⟩ := QGood1_torus ((L - 1) / 2) hL₁ G G.isClosed_mats (NeZero.pos N)
  have hLpos : (0 : ℝ) < L := by positivity
  let b := min a (min c c' / L)
  have hb : 0 < b := by unfold b; positivity
  let α := min (1 / 32) (b / (18 * (L : ℝ) ^ 2))
  have hα : 0 < α := by unfold α; positivity
  have hαb : 18 * (L : ℝ) ^ 2 * α ≤ b := by
    rw [mul_comm]
    exact (le_div_iff₀ (by positivity)).mp (min_le_right _ _)
  refine ⟨max m 2 + 2, α, hα, fun P hP hreg S hSL hM Ω V hV ↦ ?_⟩
  -- Refining the grid supplies the separation.
  have hmS : max m 2 ≤ S.mM := by omega
  let T := WalkLocal.retainedBaseReblock S (max m 2) hmS (retained_base_cells hmS)
  have hTL : T.L = L := hSL
  have hTR : 21 * L ≤ T.R := by
    rw [retainedBaseReblock_R, hSL]
    calc
      21 * L ≤ L ^ 2 := by nlinarith
      _ ≤ L ^ (S.mM - max m 2) := Nat.pow_le_pow_right (by omega) (by omega)
      _ ≤ _ := Nat.le_mul_of_pos_left _ S.one_le_R
  have hTm : 2 ≤ T.mM := le_max_right _ _
  have hTV : IsSmallNear T G V Ω α := hV.retainedBaseReblock hmS _
  obtain ⟨B, u, hu, hB, he, hr⟩ := hTV.exists_regField_gauge hG hα.le (min_le_left _ _)
  rw [hTL] at hr
  have hrb : SeqDomBox.RegField T B b :=
    ⟨fun i x μ hx hx' ↦ (hr.hA i x μ hx hx').trans (by gcongr),
      fun i x μ ν hx hx' ↦ (hr.hdA i x μ ν hx hx').trans (by gcongr)⟩
  have hra : SeqDomBox.RegField T B a :=
    ⟨fun i x μ hx hx' ↦ (hrb.hA i x μ hx hx').trans (by gcongr; exact min_le_left _ _),
      fun i x μ ν hx hx' ↦ (hrb.hdA i x μ ν hx hx').trans (by gcongr; exact min_le_left _ _)⟩
  have hW := hP.congr_lieC (hG := hG) G.lieC_identityComponent
    (hreg h₀ T hTL (le_max_left _ _) hTR Ω hTV.wide B
      (fun μ x ↦ by rw [G.lieC_identityComponent]; exact hB μ x) hra)
  -- The averages are small at the regular field. The gauge may take values in any component.
  have hn := RetainedSmallField.level_size_all T (hTm.trans T.mM_le)
  have hRM : 2 * (T.L : ℝ) ≤ ((T.R * T.L ^ T.mM : ℕ) : ℝ) := by
    have h₂ : 2 * T.L ≤ T.R := by omega
    exact_mod_cast h₂.trans (Nat.le_mul_of_pos_right _ (pow_pos T.Lpos _))
  have hh : hS T = (L - 1) / 2 := by rw [hS, hTL]
  have hbc : b * T.L ≤ min c c' := by
    rw [hTL]
    exact (le_div_iff₀ hLpos).mp (min_le_right _ _)
  have hW' := hP.gauge hu (hgood T hh hRM hn hrb hb.le (hbc.trans (min_le_left _ _)))
    (hgood' T hh hRM hn hrb hb.le (hbc.trans (min_le_right _ _))) hW
  obtain ⟨hQ', hQ⟩ := averages_eq_of_agree (S := T) (V := V) (W := (cfgX B).gauge u) hTm
    (by omega) hTV.wide
    fun μ x hx hx' ↦ he μ x (nearD_subset_layerNbhd (mem_nearD_of_mem hx))
      (nearD_subset_layerNbhd (mem_nearD_of_mem hx'))
  exact hP.of_reblock (hP.of_agree he hQ' hQ hW')

end CoreLean.WilsonLoop
