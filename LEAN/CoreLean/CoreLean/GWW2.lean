module

public import CoreLean.WalkIsWide
public import CoreLean.GWW1
public import CoreLean.SBW4
public import CoreLean.LocalUnitsProof

@[expose] public section

/-! # `lem:g-walks`: supports in the local Dirichlet domain

BALABAN_CORE.tex, proof of `lem:g-walks`, "the identity" (l. 9962): `lem:domain-difference`(ii) is applied to
`Q'^*χC χQ'G'u` (in `T₁`), to `u = 𝒢_□J` (in `T₃`), and to `Q'^*χ_□ξ` (in `ρ₂`), which vanish outside the local
Dirichlet domain: the averages `Q'^*` of data at the points within `2Ma_j` of the centre of `□` live on blocks within
`3Ma_j` of it (`Qsd_supp_near`), and `𝒢_□J = D^*h_□G_□h_□J` lives within `a₀` of the support of `h_□`
(`gwG_supp`).
* `Qsd_supp_near`, `gwG_supp`. -/

open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean
namespace WalkFamilies

open Lattices SeqDom SequenceAverages WalkBridge WalkLocal PartitionUnity SequenceOperators SmallFieldBlocks
  SmallFieldDecay SFBounds CompressedInverse WalkIdentities

variable {N : ℕ} [NeZero N] {G : GaugeGroup N} (hG : G.LieInput)
variable {S : SeqDom} (hM : 12 ≤ S.L ^ S.mM) (hR : 12 * S.L ≤ S.R)
variable {e m' : ℕ} (hme : m' + 1 ≤ e) (heM : e + 1 ≤ S.mM)
variable {ΩD : Set (Tor (ellT S.L S.mT))} (hD : GridDirichlet S hM hR ΩD) [Fact (S.IsWide ΩD)]

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "Fine" => Site (SequenceAverages.N0 S)
local notation "Op" => Module.End ℂ (Fine → Mat)

/-- A site within `3Ma_j` of the centre of a cube of `𝒟` lies in its local Dirichlet domain. -/
lemma mem_cubeD_of_near {q : Cube S hM hR} (hq : (toDomainsDirichlet S hM hR hD).InD q) {x : Fine}
    (hx : dist (S.ef x) (cubeC hM hR (q := q)) < 3 * sM S q.1) :
    x ∈ cubeD (S := S) hM hR (inD_of_inDdir S hM hR hD hq) hme heM := by
  have hs := sM_pos (S := S) q.1
  show dist (S.ef x) (cubeC hM hR (q := q)) ≤ (cubeLoc hM hR hme heM (r := 0) (inD_of_inDdir S hM hR hD hq)).ρ 0
  have : (cubeLoc hM hR hme heM (r := 0) (inD_of_inDdir S hM hR hD hq)).ρ 0 =
      (5 + (0 : ℕ) : ℝ) * sM S q.1 + 2 * ((S.L ^ e : ℕ) : ℝ) * ∑ i ∈ Finset.Ico 0 (q.1 : ℕ), sp S.L S.k i := rfl
  rw [this]
  have h0' : 0 ≤ 2 * ((S.L ^ e : ℕ) : ℝ) * ∑ i ∈ Finset.Ico 0 (q.1 : ℕ), sp S.L S.k i :=
    mul_nonneg (by positivity) (Finset.sum_nonneg fun i _ => (Lattices.sp_pos (k := S.k) S.Lpos i).le)
  push_cast at h0' ⊢
  linarith

/-- **`Q'^*μ` vanishes outside the local Dirichlet domain** if `μ` vanishes at the sites farther than `2Ma_j` from the
centre of `□`. -/
theorem Qsd_supp_near (U : Config N (SequenceAverages.N0 S)) {q : Cube S hM hR}
    (hq : (toDomainsDirichlet S hM hR hD).InD q) (μ : Fine → Mat)
    (hμ : ∀ y, 2 * sM S q.1 < dist (S.ef y) (cubeC hM hR (q := q)) → μ y = 0) {x : Fine}
    (hx : x ∉ cubeD (S := S) hM hR (inD_of_inDdir S hM hR hD hq) hme heM) :
    Qsd S U μ x = 0 := by
  classical
  set y' := bc S.toDomSeq x with hy'
  change QpseqStar S (fun _ => True) (fun W => LogM (W : Mat)) U (RpL S μ) x = 0
  rw [QpseqStar_eq]
  change Ad (Wf S U y' x)⁻¹ (extB S (RpL S μ) y') = 0
  rw [extB_RpL, ite_eq_left (bc_mem_detB S x)]
  by_cases hfar : 2 * sM S q.1 < dist (S.ef y') (cubeC hM hR (q := q))
  · rw [hμ y' hfar]
    simp [Ad]
  · exfalso
    apply hx
    push Not at hfar
    have hL1 : (1 : ℝ) ≤ S.L := by exact_mod_cast S.Lpos
    have ha0 := SequenceAverages.a0_pos S
    have hs := sM_pos (S := S) q.1
    have hscy : S.toDomSeq.sc y' ≤ (q.1 : ℕ) + 1 := sc_le_of_near10 hD hq (by linarith)
    have hxb := SFBounds.mem_blk_bc S x
    have hd1 := SFBounds.dinf_lt_of_blk S hxb
    have hyx : dist (S.ef y') (S.ef x) < (S.L : ℝ) ^ S.toDomSeq.sc y' * SequenceAverages.a0 S := by
      rw [dist_eq_norm]
      show ‖emb S.L S.k S.mT y' - emb S.L S.k S.mT x‖ < _
      rw [norm_emb_sub S.Lpos (N0_eq S), Blocks.dinf_comm]
      exact mul_lt_mul_of_pos_right hd1 (eta_pos S.Lpos)
    have hp : (S.L : ℝ) ^ S.toDomSeq.sc y' * SequenceAverages.a0 S ≤ sM S q.1 :=
      (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hL1 hscy) ha0.le).trans (pow_succ_a0_le q.1 hM)
    have := dist_triangle (S.ef x) (S.ef y') (cubeC hM hR (q := q))
    rw [dist_comm] at hyx
    exact mem_cubeD_of_near hM hR hme heM hD hq (by linarith)

/-- **`𝒢_□J` vanishes outside the local Dirichlet domain.** -/
theorem gwG_supp (U : Config N (SequenceAverages.N0 S)) {q : Cube S hM hR}
    (hq : (toDomainsDirichlet S hM hR hD).InD q) (J : Form1 N (SequenceAverages.N0 S)) {x : Fine}
    (hx : x ∉ cubeD (S := S) hM hR (inD_of_inDdir S hM hR hD hq) hme heM) :
    gwG hG hM hR hme heM hD U q J x = 0 := by
  classical
  have hs := sM_pos (S := S) q.1
  have ha0 := SequenceAverages.a0_pos S
  have hL1 : (1 : ℝ) ≤ S.L := by exact_mod_cast S.Lpos
  have ha0s : SequenceAverages.a0 S ≤ sM S q.1 := by
    have h1 := pow_succ_a0_le (S := S) q.1 hM
    have h2 : (1 : ℝ) ≤ (S.L : ℝ) ^ ((q.1 : ℕ) + 1) := one_le_pow₀ hL1
    nlinarith
  have hzero : ∀ z : Fine, dist (S.ef z) (S.ef x) ≤ SequenceAverages.a0 S → hWDir S hM hR hD q z = 0 := by
    intro z hz
    by_contra h0
    have hzc := dist_lt_of_hW_ne hM hR (q := q) (dir_cutoff_ne_zero hM hR hD h0)
    apply hx
    have := dist_triangle (S.ef x) (S.ef z) (cubeC hM hR (q := q))
    rw [dist_comm] at hz
    exact mem_cubeD_of_near hM hR hme heM hD hq (by linarith)
  set X := vectorCubeGreen hM hR hme heM hD hG U q (HL (hWDir S hM hR hD q) J) with hX
  set w := HL (hWDir S hM hR hD q) X with hw
  have hwz : ∀ μ (z : Fine), hWDir S hM hR hD q z = 0 → w μ z = 0 := by
    intro μ z hz
    show hmul (hWDir S hM hR hD q) (X μ) z = 0
    simp [hmul, hz]
  change Ds1 ((SequenceAverages.a0 S : ℝ) : ℂ) U w x = 0
  unfold Ds1
  refine Finset.sum_eq_zero fun μ _ => ?_
  have h1 : w μ x = 0 := hwz μ x (hzero x (by simp [ha0.le]))
  have h2 : w μ (x - unit _ μ) = 0 := by
    refine hwz μ _ (hzero _ ?_)
    have := dist_ef_add_unit (S := S) (x - unit _ μ) μ
    rwa [sub_add_cancel, dist_comm] at this
  simp [Dbw, h1, h2, Ad]

end WalkFamilies
end CoreLean

end
