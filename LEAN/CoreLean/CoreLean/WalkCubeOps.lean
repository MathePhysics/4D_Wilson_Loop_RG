/-
`lem:cube-small-field` of BALABAN_CORE.tex for the local sequence `cubeLoc` of a cube of the partition of unity, with
the Dirichlet domain `cubeDir`, on the fine model (`a₀ = 1`): for a configuration small on `□̃^{r+5}` with numbers
`(α, α₁)`, the field `B` of `small_field_B` is regular for the local sequence on the bonds near `cubeDir` with the
constant `18L²(α + α₁)` (part (iii) of the core), and `G'` of the local sequence at `𝐔` is the conjugate by
`Ad_{v⁻¹}` of `G'` at `e^{i truncD B}`, whose bounds are those of `ScalarHyp`.

* `sum_sp_le`: `Σ_{i<j}a_i ≤ a_j/2`;
* `rho_zero_add_le`: `ρ₀ + 3a₀ ≤ (r + 6)Ma_j` (`R₀M₀ = L^e`, `e + 1 ≤ m_M`);
* `near_mem_tcube`: the sites within the distance `2` of `nearD cubeDir` lie in `□̃^{r+5}`;
* `layer_le`: the layers of the local sequence have the indices `≤ j + 1`;
* `regB`: `RegFieldOn` of `B` for the local sequence;
* `cube_fine_ops`: `lem:cube-small-field`(iii) for `G'` of the fine model.
-/
module

public import CoreLean.WalkSmall
public import CoreLean.SFFineOps

@[expose] public section

open Set
open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean
namespace WalkLocal

open Lattices SmallFieldBlocks SmallFieldDecay SFBounds SFBox WalkBridge PartitionUnity CompressedInverse

variable {N : ℕ}

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "GLN" => (Matrix (Fin N) (Fin N) ℂ)ˣ

/-- `Σ_{i<j}a_i ≤ a_j/2` (`L ≥ 3`). -/
lemma sum_sp_le (S : SeqDom) (j : ℕ) : ∑ i ∈ Finset.Ico 0 j, sp S.L S.k i ≤ (S.L : ℝ) ^ j * eta S.L S.k / 2 := by
  have hL : (3 : ℝ) ≤ S.L := by exact_mod_cast S.three_le_L
  have hg : (∑ i ∈ Finset.range j, (S.L : ℝ) ^ i) * ((S.L : ℝ) - 1) = (S.L : ℝ) ^ j - 1 := geom_sum_mul _ _
  have e : ∑ i ∈ Finset.Ico 0 j, sp S.L S.k i = (∑ i ∈ Finset.range j, (S.L : ℝ) ^ i) * eta S.L S.k := by
    rw [← Finset.range_eq_Ico, Finset.sum_mul]; rfl
  rw [e]
  have hs0 : 0 ≤ ∑ i ∈ Finset.range j, (S.L : ℝ) ^ i := Finset.sum_nonneg fun i _ => by positivity
  have h2 : (∑ i ∈ Finset.range j, (S.L : ℝ) ^ i) * 2 ≤ (S.L : ℝ) ^ j := by nlinarith
  have heta := eta_pos (k := S.k) S.Lpos
  nlinarith

variable {S : SeqDom} (hM : 12 ≤ S.L ^ S.mM) (hR : 12 * S.L ≤ S.R) {e m' r : ℕ} (hme : m' + 1 ≤ e)
  (heM : e + 1 ≤ S.mM) {q : (WalkBridge.toScales S hM hR).Idx} (hq : (WalkBridge.toDomains S hM hR).InD q)

/-- **`ρ₀ + 3a₀ ≤ (r + 6)Ma_j`.** -/
lemma rho_zero_add_le :
    (cubeLoc hM hR hme heM (r := r) hq).ρ 0 + 3 * eta S.L S.k ≤ (((r + 5 : ℕ) : ℝ) + 1) * sM S q.1 := by
  have hρ : (cubeLoc hM hR hme heM (r := r) hq).ρ 0 =
      (5 + r : ℝ) * sM S q.1 + 2 * ((S.L ^ e : ℕ) : ℝ) * ∑ i ∈ Finset.Ico 0 (q.1 : ℕ), sp S.L S.k i := rfl
  have hsM : sM S q.1 = ((S.L : ℝ) ^ S.mM * (S.L : ℝ) ^ (q.1 : ℕ)) * eta S.L S.k := by
    simp only [sM, sp]; push_cast; ring
  have hL : (3 : ℝ) ≤ S.L := by exact_mod_cast S.three_le_L
  have heta := eta_pos (k := S.k) S.Lpos
  have hsum := sum_sp_le S (q.1 : ℕ)
  have h1 : (S.L : ℝ) ^ e * 3 ≤ (S.L : ℝ) ^ S.mM := by
    calc (S.L : ℝ) ^ e * 3 ≤ (S.L : ℝ) ^ e * S.L := mul_le_mul_of_nonneg_left hL (by positivity)
      _ = (S.L : ℝ) ^ (e + 1) := by ring
      _ ≤ (S.L : ℝ) ^ S.mM := pow_le_pow_right₀ (by linarith) heM
  have h2 : (9 : ℝ) ≤ (S.L : ℝ) ^ S.mM := by
    have : ((12 : ℕ) : ℝ) ≤ ((S.L ^ S.mM : ℕ) : ℝ) := by exact_mod_cast hM
    push_cast at this
    linarith
  have hj1 : (1 : ℝ) ≤ (S.L : ℝ) ^ (q.1 : ℕ) := one_le_pow₀ (by linarith)
  have hLe : (0 : ℝ) ≤ (S.L : ℝ) ^ e := by positivity
  rw [hρ, hsM]
  push_cast
  have hA : 2 * (S.L : ℝ) ^ e * ∑ i ∈ Finset.Ico 0 (q.1 : ℕ), sp S.L S.k i ≤
      (S.L : ℝ) ^ e * ((S.L : ℝ) ^ (q.1 : ℕ) * eta S.L S.k) := by nlinarith
  have hB : (S.L : ℝ) ^ e * ((S.L : ℝ) ^ (q.1 : ℕ) * eta S.L S.k) * 3 ≤
      (S.L : ℝ) ^ S.mM * (S.L : ℝ) ^ (q.1 : ℕ) * eta S.L S.k := by
    have := mul_le_mul_of_nonneg_right h1 (by positivity : (0 : ℝ) ≤ (S.L : ℝ) ^ (q.1 : ℕ) * eta S.L S.k)
    nlinarith
  have hC : 3 * eta S.L S.k * 3 ≤ (S.L : ℝ) ^ S.mM * (S.L : ℝ) ^ (q.1 : ℕ) * eta S.L S.k := by
    have h4 : (9 : ℝ) ≤ (S.L : ℝ) ^ S.mM * (S.L : ℝ) ^ (q.1 : ℕ) := by nlinarith
    nlinarith
  have hrr : (0 : ℝ) ≤ r := Nat.cast_nonneg r
  nlinarith

/-- **The sites within the distance `2` of a site of `nearD cubeDir` lie in `□̃^{r+5}`.** -/
lemma near_mem_tcube {x x' : Site (SequenceAverages.N0 S)}
    (hx : x ∈ nearD (cubeLoc hM hR hme heM (r := r) hq).toSeqDom (cubeDir (S := S) hM hR hme heM (r := r) hq))
    (hxx : Blocks.dinf x' x ≤ 2) : x' ∈ tcube S q.1 (cubeC hM hR (q := q)) (r + 5) := by
  obtain ⟨y, hy, hxy⟩ := hx
  change Site (SequenceAverages.N0 S) at y
  have hxy' : @Blocks.dinf (SequenceAverages.N0 S) x y ≤ 1 := hxy
  have hd : Blocks.dinf x' y ≤ 3 := (Blocks.dinf_triangle x' x y).trans (by omega)
  have heta := eta_pos (k := S.k) S.Lpos
  have h1 : ‖S.ef x' - S.ef y‖ ≤ 3 * eta S.L S.k := by
    rw [norm_emb_sub S.Lpos (SequenceAverages.N0_eq S)]
    have : (Blocks.dinf x' y : ℝ) ≤ 3 := by exact_mod_cast hd
    nlinarith
  have hy' : dist (S.ef y) (cubeC hM hR (q := q)) ≤ (cubeLoc hM hR hme heM (r := r) hq).ρ 0 := hy
  have h2 := LocalSpec.dist_le_of_close h1 hy'
  have h3 := rho_zero_add_le hM hR hme heM (r := r) hq
  show dist (S.ef x') (cubeC hM hR (q := q)) ≤ (((r + 5 : ℕ) : ℝ) + 1) * sM S q.1
  linarith

/-- **The layers of the local sequence have the indices `≤ j + 1`.** -/
lemma layer_le {i : ℕ} {z : Tor (ellT S.L S.mT)} (hz : z ∈ (cubeLoc hM hR hme heM (r := r) hq).Ωl i) :
    i ≤ (q.1 : ℕ) + 1 := by
  by_contra h
  push_neg at h
  have hD := cubeLoc hM hR hme heM (r := r) hq
  have hi : i ≠ 0 := by omega
  have h' := (cubeLoc hM hR hme heM (r := r) hq).Ωl_subset_tgt hi hz
  rw [(cubeLoc hM hR hme heM (r := r) hq).tgt_gt (show (cubeLoc hM hR hme heM (r := r) hq).j + 1 < i from h)] at h'
  exact h'

/-- **`B` is regular for the local sequence on the bonds near `cubeDir`**, with the constant `18L²(α + α₁)`, given
the bounds of `small_field_B` on the bonds of `□̃^{r+5}`. -/
theorem regB {B : Fin 4 → Site (SequenceAverages.N0 S) → Mat} {α α₁ : ℝ} (hα : 0 ≤ α + α₁)
    (hval : ∀ μ x, x ∈ tcube S q.1 (cubeC hM hR (q := q)) (r + 5) →
      x + unit _ μ ∈ tcube S q.1 (cubeC hM hR (q := q)) (r + 5) → (S.L : ℝ) ^ (q.1 : ℕ) * ‖B μ x‖ ≤ 9 * (α + α₁))
    (hdiff : ∀ μ ν x, x ∈ tcube S q.1 (cubeC hM hR (q := q)) (r + 5) →
      x + unit _ ν ∈ tcube S q.1 (cubeC hM hR (q := q)) (r + 5) →
      x + unit _ μ ∈ tcube S q.1 (cubeC hM hR (q := q)) (r + 5) →
      x + unit _ μ + unit _ ν ∈ tcube S q.1 (cubeC hM hR (q := q)) (r + 5) →
      ((S.L : ℝ) ^ (q.1 : ℕ)) ^ 2 * ‖B ν (x + unit _ μ) - B ν x‖ ≤ 18 * (α + α₁)) :
    RegFieldOn (cubeLoc hM hR hme heM (r := r) hq).toSeqDom (cubeDir (S := S) hM hR hme heM (r := r) hq) B
      (18 * (S.L : ℝ) ^ 2 * (α + α₁)) := by
  have hL : (3 : ℝ) ≤ S.L := by exact_mod_cast S.three_le_L
  have hLpos : (0 : ℝ) < S.L := by linarith
  have hmem : ∀ x x', x ∈ nearD (cubeLoc hM hR hme heM (r := r) hq).toSeqDom (cubeDir (S := S) hM hR hme heM (r := r) hq) →
      Blocks.dinf x' x ≤ 2 → x' ∈ tcube S q.1 (cubeC hM hR (q := q)) (r + 5) :=
    fun x x' hx hxx => near_mem_tcube hM hR hme heM hq hx hxx
  have hu1 : ∀ x (μ : Fin 4), Blocks.dinf (x + unit (SequenceAverages.N0 S) μ) x ≤ 2 :=
    fun x μ => (dinf_add_unit x μ).trans (by norm_num)
  have hu2 : ∀ x (μ ν : Fin 4), Blocks.dinf (x + unit (SequenceAverages.N0 S) μ + unit _ ν) x ≤ 2 := fun x μ ν =>
    (Blocks.dinf_triangle _ (x + unit _ μ) x).trans (add_le_add (dinf_add_unit _ ν) (dinf_add_unit x μ))
  have hself : ∀ x : Site (SequenceAverages.N0 S), Blocks.dinf x x ≤ 2 := fun x => by rw [dinf_self'']; omega
  refine ⟨fun i x μ hx hxi _ => ?_, fun i x μ ν hx _ hxi _ => ?_⟩
  · have hi := layer_le hM hR hme heM hq hxi
    have h1 := hval μ x (hmem x x hx (hself x)) (hmem x _ hx (hu1 x μ))
    have hLj : (0 : ℝ) < (S.L : ℝ) ^ (q.1 : ℕ) := by positivity
    have hpow : (S.L : ℝ) ^ i ≤ (S.L : ℝ) * (S.L : ℝ) ^ (q.1 : ℕ) := by
      calc (S.L : ℝ) ^ i ≤ (S.L : ℝ) ^ ((q.1 : ℕ) + 1) := pow_le_pow_right₀ (by linarith) hi
        _ = _ := by ring
    have hLi : (0 : ℝ) < (S.L : ℝ) ^ i := by positivity
    show ‖B μ x‖ ≤ 18 * (S.L : ℝ) ^ 2 * (α + α₁) * ((S.L : ℝ) ^ i)⁻¹
    rw [← div_eq_mul_inv, le_div_iff₀ hLi]
    have hB : ‖B μ x‖ * (S.L : ℝ) ^ (q.1 : ℕ) ≤ 9 * (α + α₁) := by rw [mul_comm]; exact h1
    have hn := norm_nonneg (B μ x)
    calc ‖B μ x‖ * (S.L : ℝ) ^ i ≤ ‖B μ x‖ * ((S.L : ℝ) * (S.L : ℝ) ^ (q.1 : ℕ)) :=
          mul_le_mul_of_nonneg_left hpow hn
      _ = (S.L : ℝ) * (‖B μ x‖ * (S.L : ℝ) ^ (q.1 : ℕ)) := by ring
      _ ≤ (S.L : ℝ) * (9 * (α + α₁)) := mul_le_mul_of_nonneg_left hB hLpos.le
      _ ≤ 18 * (S.L : ℝ) ^ 2 * (α + α₁) := by
          nlinarith [mul_nonneg (mul_nonneg hLpos.le hα) (by linarith : (0 : ℝ) ≤ 2 * S.L - 1)]
  · have hi := layer_le hM hR hme heM hq hxi
    have h1 := hdiff ν μ x (hmem x x hx (hself x)) (hmem x _ hx (hu1 x μ)) (hmem x _ hx (hu1 x ν))
      (hmem x _ hx (hu2 x ν μ))
    have hLj : (0 : ℝ) < (S.L : ℝ) ^ (q.1 : ℕ) := by positivity
    have hpow : (S.L : ℝ) ^ (2 * i) ≤ (S.L : ℝ) ^ 2 * ((S.L : ℝ) ^ (q.1 : ℕ)) ^ 2 := by
      calc (S.L : ℝ) ^ (2 * i) ≤ (S.L : ℝ) ^ (2 * ((q.1 : ℕ) + 1)) := pow_le_pow_right₀ (by linarith) (by omega)
        _ = _ := by ring
    have hLi : (0 : ℝ) < (S.L : ℝ) ^ (2 * i) := by positivity
    show ‖B μ (x + unit _ ν) - B μ x‖ ≤ 18 * (S.L : ℝ) ^ 2 * (α + α₁) * ((S.L : ℝ) ^ (2 * i))⁻¹
    rw [← div_eq_mul_inv, le_div_iff₀ hLi]
    have hn := norm_nonneg (B μ (x + unit _ ν) - B μ x)
    have hB : ‖B μ (x + unit _ ν) - B μ x‖ * ((S.L : ℝ) ^ (q.1 : ℕ)) ^ 2 ≤ 18 * (α + α₁) := by
      rw [mul_comm]; exact h1
    calc ‖B μ (x + unit _ ν) - B μ x‖ * (S.L : ℝ) ^ (2 * i) ≤
          ‖B μ (x + unit _ ν) - B μ x‖ * ((S.L : ℝ) ^ 2 * ((S.L : ℝ) ^ (q.1 : ℕ)) ^ 2) :=
          mul_le_mul_of_nonneg_left hpow hn
      _ = (S.L : ℝ) ^ 2 * (‖B μ (x + unit _ ν) - B μ x‖ * ((S.L : ℝ) ^ (q.1 : ℕ)) ^ 2) := by ring
      _ ≤ (S.L : ℝ) ^ 2 * (18 * (α + α₁)) := mul_le_mul_of_nonneg_left hB (by positivity)
      _ = 18 * (S.L : ℝ) ^ 2 * (α + α₁) := by ring
/-- **`lem:cube-small-field`(iii) for `G'` of the fine model**: for a configuration small on `□̃^{r+5}` with numbers
`(α, α₁)`, `α + α₁ ≤ 1/32` and `18L²(α + α₁) ≤ a`, there are a field `B` with values in `𝔤^c` and a gauge
transformation `u` with values in `G` such that the compressed kernel of the local sequence at `𝐔` is invertible,
`G'_□ = Ad_uG'(e^{i truncD B})Ad_u⁻¹`, and the scalar hypotheses hold at `truncD B` with the constant `18L²(α + α₁)`. -/
theorem cube_fine_ops [NeZero N] (G : GaugeGroup N) (hGc : IsClosed G.mats) (hG : G.LieInput) (hN : 1 ≤ N)
    (hconn : IsConnected (G.carrier : Set (Matrix (Fin N) (Fin N) ℂ)ˣ)) (L : ℕ) (hL : 3 ≤ L) :
    ∃ m0 : ℕ, 2 ≤ m0 ∧ ∃ a KoW CW' : ℝ, 0 < a ∧
      ∀ (S : SeqDom) (hM : 12 ≤ S.L ^ S.mM) (hR : 12 * S.L ≤ S.R) {e m' r : ℕ} (hme : m' + 1 ≤ e)
        (heM : e + 1 ≤ S.mM) {q : (WalkBridge.toScales S hM hR).Idx} (hq : (WalkBridge.toDomains S hM hR).InD q),
        r ≤ 4 → 2 ≤ e → S.L = L → m0 ≤ m' → 21 * L ≤ S.L ^ (e - m') →
        ∀ (U : Config N (SequenceAverages.N0 S)) (α α₁ : ℝ), 0 ≤ α → 0 ≤ α₁ → α + α₁ ≤ 1 / 32 →
          18 * (S.L : ℝ) ^ 2 * (α + α₁) ≤ a →
          SmallOn G S q.1 (tcube S q.1 (cubeC hM hR (q := q)) (r + 5)) U α α₁ →
          ∃ (B : Fin 4 → Site (SequenceAverages.N0 S) → Mat) (u : Site (SequenceAverages.N0 S) → GLN),
            (∀ x, u x ∈ G.carrier) ∧ (∀ μ x, B μ x ∈ G.lieC) ∧
            MCond (cubeLoc hM hR hme heM (r := r) hq).toSeqDom N ∧
            IsUnit (ckern (piD (cubeDir (S := S) hM hR hme heM (r := r) hq))
              (DeltaS (cubeDS hM hR hme heM (r := r) hq) U (cubeW hM hR hme heM (r := r) hq U))) ∧
            Gp' (cubeLoc hM hR hme heM (r := r) hq).toSeqDom.toDomSeq U (Wf (cubeLoc hM hR hme heM (r := r) hq).toSeqDom U)
                (cubeDir (S := S) hM hR hme heM (r := r) hq) =
              SFCov.AdL0 (cubeLoc hM hR hme heM (r := r) hq).toSeqDom u *
                Gp' (cubeLoc hM hR hme heM (r := r) hq).toSeqDom.toDomSeq
                  (cfgX (truncD (cubeLoc hM hR hme heM (r := r) hq).toSeqDom (cubeDir (S := S) hM hR hme heM (r := r) hq) B))
                  (Wf (cubeLoc hM hR hme heM (r := r) hq).toSeqDom
                    (cfgX (truncD (cubeLoc hM hR hme heM (r := r) hq).toSeqDom (cubeDir (S := S) hM hR hme heM (r := r) hq) B)))
                  (cubeDir (S := S) hM hR hme heM (r := r) hq) *
                SFCov.AdL0 (cubeLoc hM hR hme heM (r := r) hq).toSeqDom (fun x => (u x)⁻¹) ∧
            ScalarHyp (cubeLoc hM hR hme heM (r := r) hq).toSeqDom
              (truncD (cubeLoc hM hR hme heM (r := r) hq).toSeqDom (cubeDir (S := S) hM hR hme heM (r := r) hq) B)
              (18 * (S.L : ℝ) ^ 2 * (α + α₁))
              (Wf (cubeLoc hM hR hme heM (r := r) hq).toSeqDom
                (cfgX (truncD (cubeLoc hM hR hme heM (r := r) hq).toSeqDom (cubeDir (S := S) hM hR hme heM (r := r) hq) B)))
              (etaW (cubeLoc hM hR hme heM (r := r) hq).toSeqDom N KoW CW' (18 * (S.L : ℝ) ^ 2 * (α + α₁)))
              (cubeDir (S := S) hM hR hme heM (r := r) hq) (dsf0 (cubeLoc hM hR hme heM (r := r) hq).toSeqDom) ∧
            piD (N := N) (n := SequenceAverages.N0 (cubeLoc hM hR hme heM (r := r) hq).toSeqDom) (cubeDir (S := S) hM hR hme heM (r := r) hq) * DeltaS (cubeLoc hM hR hme heM (r := r) hq).toSeqDom.toDomSeq U (Wf (cubeLoc hM hR hme heM (r := r) hq).toSeqDom U) =
              piD (N := N) (n := SequenceAverages.N0 (cubeLoc hM hR hme heM (r := r) hq).toSeqDom) (cubeDir (S := S) hM hR hme heM (r := r) hq) * DeltaS (cubeLoc hM hR hme heM (r := r) hq).toSeqDom.toDomSeq ((cfgX (truncD (cubeLoc hM hR hme heM (r := r) hq).toSeqDom (cubeDir (S := S) hM hR hme heM (r := r) hq) B)).gauge u) (Wf (cubeLoc hM hR hme heM (r := r) hq).toSeqDom ((cfgX (truncD (cubeLoc hM hR hme heM (r := r) hq).toSeqDom (cubeDir (S := S) hM hR hme heM (r := r) hq) B)).gauge u)) ∧
            DeltaS (cubeLoc hM hR hme heM (r := r) hq).toSeqDom.toDomSeq ((cfgX (truncD (cubeLoc hM hR hme heM (r := r) hq).toSeqDom (cubeDir (S := S) hM hR hme heM (r := r) hq) B)).gauge u) (Wf (cubeLoc hM hR hme heM (r := r) hq).toSeqDom ((cfgX (truncD (cubeLoc hM hR hme heM (r := r) hq).toSeqDom (cubeDir (S := S) hM hR hme heM (r := r) hq) B)).gauge u)) * SFCov.AdL0 (cubeLoc hM hR hme heM (r := r) hq).toSeqDom u =
              SFCov.AdL0 (cubeLoc hM hR hme heM (r := r) hq).toSeqDom u * DeltaS (cubeLoc hM hR hme heM (r := r) hq).toSeqDom.toDomSeq (cfgX (truncD (cubeLoc hM hR hme heM (r := r) hq).toSeqDom (cubeDir (S := S) hM hR hme heM (r := r) hq) B)) (Wf (cubeLoc hM hR hme heM (r := r) hq).toSeqDom (cfgX (truncD (cubeLoc hM hR hme heM (r := r) hq).toSeqDom (cubeDir (S := S) hM hR hme heM (r := r) hq) B))) := by
  obtain ⟨m0, hm0, a, KoW, CW', ha, hF⟩ := fine_ops_sfG G hGc hG hN hconn L hL
  refine ⟨m0, hm0, a, KoW, CW', ha, ?_⟩
  intro S hM hR e m' r hme heM q hq hr he hSL hm hRe U α α₁ hα hα₁ hsum hsa hS
  obtain ⟨B, u, huG, hBc, hUe, hval, hdiff⟩ := small_field_B G hG hα hα₁ hsum hS
  have hW := cubeDir_wide hM hR hme heM (r := r) hq he
  have hreg := regB hM hR hme heM (r := r) hq (by linarith) hval hdiff
  have hU : ∀ μ x, x ∈ nearD (cubeLoc hM hR hme heM (r := r) hq).toSeqDom (cubeDir (S := S) hM hR hme heM (r := r) hq) →
      U μ x = (cfgX B).gauge u μ x := fun μ x hx =>
    hUe μ x (near_mem_tcube hM hR hme heM hq hx
      (le_of_eq_of_le (dinf_self'' S x) (by norm_num)))
      (near_mem_tcube hM hR hme heM hq hx ((dinf_add_unit x μ).trans (by norm_num)))
  obtain ⟨hMC, hK, hGp, H, hDl, hDg⟩ := hF (cubeLoc hM hR hme heM (r := r) hq).toSeqDom hSL hm hRe B
    (18 * (S.L : ℝ) ^ 2 * (α + α₁)) (cubeDir (S := S) hM hR hme heM (r := r) hq) hW hreg (by positivity) hsa hBc u huG
    U hU
  exact ⟨B, u, huG, hBc, hMC, hK, hGp, H, hDl, hDg⟩

end WalkLocal
end CoreLean

end
