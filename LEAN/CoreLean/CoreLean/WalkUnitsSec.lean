/-
The second-order bounds of `G'` in the frame of the local sequence of a cube (BALABAN_CORE.tex, `eq:propagator-second` for
`G'_□`, used in `lem:walk-units`(iii)): for a source `D^*_𝐔g` with `g` supported in `Δ̃(y')`, bounded by `G` and with
the modulus `Λ_m` at the scale `j(y')`, and for a source `Σ_μ D_{𝐔,μ}λ_μ` of forward differences.

* `sec_div`: `|D_{𝐔,ν}G'D^*_𝐔g(x)| ≤ C_{2nd}e^{-(7/8)δd(y, y')}(Λ_m + G)` (`SFBHyp.second`);
* `sec_fw`: `|D_{𝐔,ν}G'(Σ_μD_{𝐔,μ}λ_μ)(x)| ≤ N_W C_{2nd}e^{(7/8)δ(16L²+L)}e^{-(7/8)δd(y, y')}(Λ_w + 2G)`, the source written
  as `D^*_𝐔` of the shifted form `shf λ` and decomposed into the pieces `ζ_w shf λ` of the blocks `w ∈ W(y')`
  (`shf_decomp`, `pc_supp`, `pc_bound`, `pc_mod`, `Wset_dist`, `card_Wset`).
-/
import CoreLean.WalkHolderFD
import CoreLean.ShortestExists
import CoreLean.SFSecondFw
import CoreLean.SFSecondBw

open Set
open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean
namespace WalkLocal

open Lattices SeqDom Blocks SmallFieldBlocks SFBox SFBox.SeqDomBox SFLocal LocalLaplacian InteriorSchauder
  SmallFieldDecay SmallFieldCoercivity SequenceOperators CompressedInverse SFBounds

variable {N : ℕ}

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ

variable [NeZero N]

section Frame

variable {T : SeqDom} {X : Fin 4 → Site (SequenceAverages.N0 T) → Matrix (Fin N) (Fin N) ℂ} {α₁ : ℝ}
  {η : ℝ} {ΩD : Set (Site (SequenceAverages.N0 T))} {δ : ℝ}

set_option maxHeartbeats 3200000 in
/-- **The second-order bound of `G'` for a divergence source** in the frame. -/
theorem sec_div {W : Site (SequenceAverages.N0 T) → Site (SequenceAverages.N0 T) → (Matrix (Fin N) (Fin N) ℂ)ˣ}
    (H : ScalarHyp T X α₁ W η ΩD δ) {y y' x : Site (SequenceAverages.N0 T)} (hy : y ∈ detB T.toDomSeq)
    (hy' : y' ∈ detB T.toDomSeq) (hx : x ∈ Blk T.toDomSeq ((T.toDomSeq).sc y) y)
    {g : Fin 4 → Site (SequenceAverages.N0 T) → Mat} {G Λm β : ℝ} (hG : 0 ≤ G) (hΛm : 0 ≤ Λm)
    (hβ0 : 0 < β) (hβ1 : β ≤ 1 / 2)
    (hgs : ∀ μ x', (T.L : ℝ) ^ (T.toDomSeq).sc y' ≤ (dinf x' y' : ℝ) → g μ x' = 0) (hgb : ∀ μ x', hs (g μ x') ≤ G)
    (hgm : ∀ μ (a b : Site (SequenceAverages.N0 T)), (d1 a b : ℝ) ≤ (T.L : ℝ) ^ (T.toDomSeq).sc y' →
      hs (g μ a - g μ b) ≤ Λm * ((d1 a b : ℝ) / (T.L : ℝ) ^ (T.toDomSeq).sc y') ^ β) (ν : Fin 4) :
    hs (Dfw 1 (cfgX X) ν (Gp' T.toDomSeq (cfgX X) W ΩD (Ds1L a1 (cfgX X) g)) x) ≤
      SFBHyp.C2nd T N 1 δ (Csc T N) (4 * N * (T.L : ℝ) ^ 4) α₁ β * Real.exp (-(7 / 8 * δ * T.dF y y')) * (Λm + G) := by
  have Hb := H.sfbHyp hy' (f := 0) (g := g) le_rfl hG (fun x' _ => rfl) hgs
    (fun x' => by simp [hs, hs2, ntr]) hgb
  have h := Hb.second rfl hβ0 hβ1 hΛm (fun k μ a b hab => hgm μ a b hab) hy hx ν
  simp only [nsq_one, zero_add] at h
  exact h

set_option maxHeartbeats 12800000 in
/-- **The second-order bound of `G'` for a source of forward differences** in the frame. -/
theorem sec_fw {W : Site (SequenceAverages.N0 T) → Site (SequenceAverages.N0 T) → (Matrix (Fin N) (Fin N) ℂ)ˣ}
    (H : ScalarHyp T X α₁ W η ΩD δ) {y y' x : Site (SequenceAverages.N0 T)} (hy : y ∈ detB T.toDomSeq)
    (hx : x ∈ Blk T.toDomSeq ((T.toDomSeq).sc y) y)
    {lam : Fin 4 → Site (SequenceAverages.N0 T) → Mat} {Gb Λm β : ℝ} (hGb : 0 ≤ Gb) (hΛm : 0 ≤ Λm)
    (hβ0 : 0 < β) (hβ1 : β ≤ 1 / 2)
    (hsupp : ∀ μ x', (T.L : ℝ) ^ (T.toDomSeq).sc y' ≤ (dinf x' y' : ℝ) → lam μ x' = 0)
    (hbd : ∀ μ x', hs (lam μ x') ≤ Gb)
    (hmod : ∀ μ (a b : Site (SequenceAverages.N0 T)), (d1 a b : ℝ) ≤ (T.L : ℝ) ^ (T.toDomSeq).sc y' →
      hs (lam μ a - lam μ b) ≤ Λm * ((d1 a b : ℝ) / (T.L : ℝ) ^ (T.toDomSeq).sc y') ^ β) (ν : Fin 4) :
    hs (Dfw 1 (cfgX X) ν (Gp' T.toDomSeq (cfgX X) W ΩD (fun z => ∑ μ, Dfw 1 (cfgX X) μ (lam μ) z)) x) ≤
      NW T * (SFBHyp.C2nd T N 1 δ (Csc T N) (4 * N * (T.L : ℝ) ^ 4) α₁ β *
        (Real.exp (7 / 8 * δ * (16 * (T.L : ℝ) ^ 2 + T.L)) * Real.exp (-(7 / 8 * δ * T.dF y y'))) *
          (Lw T α₁ Gb Λm + 2 * Gb)) := by
  have hRM1 : 1 ≤ T.R * T.L ^ T.mM := by have := Nat.one_le_pow T.mM T.L T.Lpos; nlinarith [T.one_le_R]
  have hL0 : (0 : ℝ) < T.L := by exact_mod_cast T.Lpos
  have hL1 : (1 : ℝ) ≤ T.L := by exact_mod_cast T.Lpos
  have hRML : (T.L : ℝ) < ((T.R * T.L ^ T.mM : ℕ) : ℝ) := by have := H.hRM8; nlinarith
  have hδ := H.hδ0
  set P : Site (SequenceAverages.N0 T) → Fin 4 → Site (SequenceAverages.N0 T) → Mat :=
    fun w μ z => (((T.toDomSeq).zeta w z : ℝ) : ℂ) • shf T X μ (lam μ) z with hP
  have hA : (fun μ => shf T X μ (lam μ)) = ∑ w ∈ Wset T y', P w := by
    funext μ z
    rw [Finset.sum_apply, Finset.sum_apply]
    exact shf_decomp T H.hRM8 X μ (hsupp μ) z
  have hsrc : (fun z => ∑ μ, Dfw 1 (cfgX X) μ (lam μ) z) = Ds1L a1 (cfgX X) (fun μ => shf T X μ (lam μ)) := by
    funext z
    have := fun μ => congrFun (Dfw_eq_Dbw_shf T 1 X μ (lam μ)) z
    simp only [Ds1L_apply, Ds1, a1, Complex.ofReal_one, this]
  rw [hsrc, hA, map_sum, map_sum]
  rw [show Dfw 1 (cfgX X) ν (∑ w ∈ Wset T y', Gp' T.toDomSeq (cfgX X) W ΩD (Ds1L a1 (cfgX X) (P w))) =
      DdL true (cfgX X) ν (∑ w ∈ Wset T y', Gp' T.toDomSeq (cfgX X) W ΩD (Ds1L a1 (cfgX X) (P w))) from rfl,
    map_sum, Finset.sum_apply]
  simp only [DdL_apply, Dd_true]
  refine (RegularAverages.hs_sum_le _ _).trans ?_
  have hLw0 : 0 ≤ Lw T α₁ Gb Λm := by unfold Lw; have := H.hα0; positivity
  have hC0 : 0 ≤ SFBHyp.C2nd T N 1 δ (Csc T N) (4 * N * (T.L : ℝ) ^ 4) α₁ β :=
    C2nd_nonneg T hδ.le (by unfold Csc; positivity) (by positivity) H.hα0 hβ0 (by linarith) 1
  set Tb := SFBHyp.C2nd T N 1 δ (Csc T N) (4 * N * (T.L : ℝ) ^ 4) α₁ β *
    (Real.exp (7 / 8 * δ * (16 * (T.L : ℝ) ^ 2 + T.L)) * Real.exp (-(7 / 8 * δ * T.dF y y'))) *
      (Lw T α₁ Gb Λm + 2 * Gb)
  have hpiece : ∀ w ∈ Wset T y', hs (Dfw 1 (cfgX X) ν (Gp' T.toDomSeq (cfgX X) W ΩD
      (Ds1L a1 (cfgX X) (P w))) x) ≤ Tb := by
    intro w hw
    have hwB : w ∈ detB T.toDomSeq := (Finset.mem_filter.1 hw).1
    have hb := sec_div H hy hwB hx (g := P w) (G := 2 * Gb) (Λm := Lw T α₁ Gb Λm) (by positivity) hLw0 hβ0 hβ1
      (fun μ x' hx' => pc_supp T H.hRM8 _ x' hx')
      (fun μ x' => (pc_bound H.hRM8 (fun μ x Z => H.hs_Ad_fw μ x Z) μ hwB x').trans
        (by linarith [hbd μ (x' + unit _ μ)]))
      (fun μ a b hab => pc_mod H.hRM8 hRM1 hRML H.hX H.hα0 (fun μ x => H.normX_le μ x)
        (fun μ x Z => H.hs_Ad_fw μ x Z) μ hw hGb hΛm hβ0 (by linarith) (hbd μ) (hmod μ) a b hab) ν
    refine hb.trans ?_
    have hd := Wset_dist T H.hRM8 hRM1 hw
    have t := T.dF_triangle y w y'
    have hE : Real.exp (-(7 / 8 * δ * T.dF y w)) ≤
        Real.exp (7 / 8 * δ * (16 * (T.L : ℝ) ^ 2 + T.L)) * Real.exp (-(7 / 8 * δ * T.dF y y')) := by
      rw [← Real.exp_add]; exact Real.exp_le_exp.2 (by nlinarith)
    simp only [Tb]
    have : 0 ≤ Lw T α₁ Gb Λm + 2 * Gb := by positivity
    have h2 : Lw T α₁ Gb Λm + 2 * Gb = Lw T α₁ Gb Λm + 2 * Gb := rfl
    calc SFBHyp.C2nd T N 1 δ (Csc T N) (4 * N * (T.L : ℝ) ^ 4) α₁ β * Real.exp (-(7 / 8 * δ * T.dF y w)) *
          (Lw T α₁ Gb Λm + 2 * Gb)
        ≤ SFBHyp.C2nd T N 1 δ (Csc T N) (4 * N * (T.L : ℝ) ^ 4) α₁ β *
          (Real.exp (7 / 8 * δ * (16 * (T.L : ℝ) ^ 2 + T.L)) * Real.exp (-(7 / 8 * δ * T.dF y y'))) *
          (Lw T α₁ Gb Λm + 2 * Gb) := by gcongr
      _ = _ := rfl
  have hT0 : 0 ≤ Tb := by simp only [Tb]; positivity
  calc ∑ w ∈ Wset T y', hs (Dfw 1 (cfgX X) ν (Gp' T.toDomSeq (cfgX X) W ΩD
        (Ds1L a1 (cfgX X) (P w))) x)
      ≤ ∑ _w ∈ Wset T y', Tb := Finset.sum_le_sum hpiece
    _ = ((Wset T y').card : ℝ) * Tb := by rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ NW T * Tb := mul_le_mul_of_nonneg_right (card_Wset T H.hRM8 hRM1 y') hT0


set_option maxHeartbeats 6400000 in
/-- **A bound for the sources supported within `2a_{j(y')}` of `y'`** from the bounds for the sources supported in
one block: the restrictions to the blocks, whose centres lie at the weighted distance `≤ 8L + 2` of `y'`
(`dF_cube_le`, `dF_bc_le`), and the number of these blocks by `eq:summation` with `α = 1/2`. -/
theorem near_src {W : Site (SequenceAverages.N0 T) → Site (SequenceAverages.N0 T) → (Matrix (Fin N) (Fin N) ℂ)ˣ}
    (H : ScalarHyp T X α₁ W η ΩD δ) (A : Module.End ℂ (Site (SequenceAverages.N0 T) → Mat))
    {y y' x : Site (SequenceAverages.N0 T)} (hy' : y' ∈ detB T.toDomSeq) {K : ℝ} (hK : 0 ≤ K)
    (hblk : ∀ w ∈ detB T.toDomSeq, ∀ l : Site (SequenceAverages.N0 T) → Mat,
      (∀ x', x' ∉ Blk T.toDomSeq ((T.toDomSeq).sc w) w → l x' = 0) → ∀ Λ : ℝ, 0 ≤ Λ → (∀ x', hs (l x') ≤ Λ) →
        hs (A l x) ≤ K * Real.exp (-(7 / 8 * δ * T.dF y w)) * Λ)
    {f : Site (SequenceAverages.N0 T) → Mat} {Λ : ℝ} (hΛ : 0 ≤ Λ)
    (hfs : ∀ x', 2 * (T.L : ℝ) ^ (T.toDomSeq).sc y' ≤ (dinf x' y' : ℝ) → f x' = 0) (hfb : ∀ x', hs (f x') ≤ Λ) :
    hs (A f x) ≤ K * Real.exp (7 / 8 * δ * (8 * T.L + 2)) *
      (Real.exp (1 / 2 * δ * (8 * T.L + 2)) * (T.toContSeq).c1 (1 / 2) δ) *
        Real.exp (-(7 / 8 * δ * T.dF y y')) * Λ := by
  classical
  have hδ := H.hδ0
  have hL1 : (1 : ℝ) ≤ T.L := by exact_mod_cast T.Lpos
  have hRM2 : 2 * (T.L : ℝ) ≤ ((T.R * T.L ^ T.mM : ℕ) : ℝ) := by have := H.hRM8; nlinarith
  have hdec : A f x = ∑ w ∈ detB T.toDomSeq, A (blkPart T.toDomSeq w f) x := by
    conv_lhs => rw [← sum_blkPart T.toDomSeq f]
    rw [map_sum, Finset.sum_apply]
  rw [hdec]
  refine (RegularAverages.hs_sum_le _ _).trans ?_
  set E := K * Real.exp (7 / 8 * δ * (8 * T.L + 2)) * Real.exp (-(7 / 8 * δ * T.dF y y')) * Λ with hEdef
  have hE0 : 0 ≤ E := by positivity
  have hterm : ∀ w ∈ detB T.toDomSeq, hs (A (blkPart T.toDomSeq w f) x) ≤
      E * (Real.exp (1 / 2 * δ * (8 * T.L + 2)) * Real.exp (-(1 / 2 * δ * T.dF y' w))) := by
    intro w hw
    by_cases hz : ∃ z, bc T.toDomSeq z = w ∧ f z ≠ 0
    · obtain ⟨z, hzw, hfz⟩ := hz
      have hzy : (dinf z y' : ℝ) < 2 * (T.L : ℝ) ^ (T.toDomSeq).sc y' := by
        by_contra hc; push_neg at hc; exact hfz (hfs z hc)
      have h1 := dF_cube_le (S := T) hRM2 hzy
      have h2 := dF_bc_le (S := T) z
      rw [hzw] at h2
      have hdw : T.dF y' w ≤ 8 * T.L + 2 := by
        have := T.dF_triangle y' z w
        linarith
      have hb := hblk w hw (blkPart T.toDomSeq w f) (blkPart_supp T.toDomSeq hw f) Λ hΛ (fun x' => by
        simp only [blkPart]; split_ifs
        · exact hfb x'
        · rw [SupportCont.hs_zero]; exact hΛ)
      refine hb.trans ?_
      have hE1 : Real.exp (-(7 / 8 * δ * T.dF y w)) ≤
          Real.exp (7 / 8 * δ * (8 * T.L + 2)) * Real.exp (-(7 / 8 * δ * T.dF y y')) := by
        rw [← Real.exp_add]
        refine Real.exp_le_exp.2 ?_
        have := T.dF_triangle y w y'
        have hs := T.dF_comm w y'
        nlinarith
      have hE2 : (1 : ℝ) ≤ Real.exp (1 / 2 * δ * (8 * T.L + 2)) * Real.exp (-(1 / 2 * δ * T.dF y' w)) := by
        rw [← Real.exp_add]; exact Real.one_le_exp (by nlinarith)
      calc K * Real.exp (-(7 / 8 * δ * T.dF y w)) * Λ
          ≤ K * (Real.exp (7 / 8 * δ * (8 * T.L + 2)) * Real.exp (-(7 / 8 * δ * T.dF y y'))) * Λ := by gcongr
        _ = E * 1 := by rw [hEdef]; ring
        _ ≤ _ := mul_le_mul_of_nonneg_left hE2 hE0
    · push_neg at hz
      have h0 : blkPart T.toDomSeq w f = 0 := by
        funext z
        simp only [blkPart, Pi.zero_apply]
        split_ifs with hzw
        · exact hz z hzw
        · rfl
      rw [h0, map_zero, Pi.zero_apply, SupportCont.hs_zero]
      positivity
  refine (Finset.sum_le_sum hterm).trans ?_
  rw [← Finset.mul_sum, ← Finset.mul_sum]
  have hsum := T.summation_fine (by norm_num : (0 : ℝ) < 1 / 2) hδ H.hRM1 hy'
  have hc0 : (0 : ℝ) ≤ Real.exp (1 / 2 * δ * (8 * T.L + 2)) := (Real.exp_pos _).le
  calc E * (Real.exp (1 / 2 * δ * (8 * T.L + 2)) *
        ∑ w ∈ detB T.toDomSeq, Real.exp (-(1 / 2 * δ * T.dF y' w)))
      ≤ E * (Real.exp (1 / 2 * δ * (8 * T.L + 2)) * (T.toContSeq).c1 (1 / 2) δ) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hsum hc0) hE0
    _ = _ := by rw [hEdef]; ring


/-- The constant of the second-order bound `sec_v1` (either kind of difference on either side). -/
def KDV1 (T : SeqDom) (N : ℕ) (δ α₁ β Λ Λm : ℝ) : ℝ :=
  2 * Real.exp (7 / 8 * δ * (T.L + 4)) *
    (NW T * (SFBHyp.C2nd T N 1 δ (Csc T N) (4 * N * (T.L : ℝ) ^ 4) α₁ β *
        Real.exp (7 / 8 * δ * (16 * (T.L : ℝ) ^ 2 + T.L)) * (Lw T α₁ Λ Λm + 2 * Λ)) +
      SFBHyp.C2nd T N 1 δ (Csc T N) (4 * N * (T.L : ℝ) ^ 4) α₁ β * (Λm + Λ))

set_option maxHeartbeats 12800000 in
/-- **`|𝒟G'𝒟'w(x)|`** for a form `w` supported in `Δ̃(y')`, bounded by `Λ`, with the modulus `Λ_m` at the scale `j(y')`
and the exponent `β ≤ 1/2`, either kind of difference on either side. -/
theorem sec_v1 {W : Site (SequenceAverages.N0 T) → Site (SequenceAverages.N0 T) → (Matrix (Fin N) (Fin N) ℂ)ˣ}
    (H : ScalarHyp T X α₁ W η ΩD δ) {y y' x : Site (SequenceAverages.N0 T)} (hy : y ∈ detB T.toDomSeq)
    (hy' : y' ∈ detB T.toDomSeq) (hx : x ∈ Blk T.toDomSeq ((T.toDomSeq).sc y) y)
    {w : Site (SequenceAverages.N0 T) → Mat} {Λ Λm β : ℝ} (hΛ : 0 ≤ Λ) (hΛm : 0 ≤ Λm) (hβ0 : 0 < β) (hβ1 : β ≤ 1 / 2)
    (hws : ∀ x', (T.L : ℝ) ^ (T.toDomSeq).sc y' ≤ (dinf x' y' : ℝ) → w x' = 0) (hwb : ∀ x', hs (w x') ≤ Λ)
    (hwm : ∀ (a b : Site (SequenceAverages.N0 T)), (d1 a b : ℝ) ≤ (T.L : ℝ) ^ (T.toDomSeq).sc y' →
      hs (w a - w b) ≤ Λm * ((d1 a b : ℝ) / (T.L : ℝ) ^ (T.toDomSeq).sc y') ^ β)
    (b : Bool) (κ : Fin 4) (b' : Bool) (ν : Fin 4) :
    hs (Dd b (cfgX X) κ (Gp' T.toDomSeq (cfgX X) W ΩD (Dd b' (cfgX X) ν w)) x) ≤
      KDV1 T N δ α₁ β Λ Λm * Real.exp (-(7 / 8 * δ * T.dF y y')) := by
  have hRM1 : 1 ≤ T.R * T.L ^ T.mM := by have := Nat.one_le_pow T.mM T.L T.Lpos; nlinarith [T.one_le_R]
  have hδ := H.hδ0
  have hL0 : (0 : ℝ) < T.L := by exact_mod_cast T.Lpos
  have hC0 : 0 ≤ SFBHyp.C2nd T N 1 δ (Csc T N) (4 * N * (T.L : ℝ) ^ 4) α₁ β :=
    C2nd_nonneg T hδ.le (by unfold Csc; positivity) (by positivity) H.hα0 hβ0 (by linarith) 1
  have hLw0 : 0 ≤ Lw T α₁ Λ Λm := by unfold Lw; have := H.hα0; positivity
  have hNW : 0 ≤ NW T := by unfold NW; positivity
  -- the single forms
  obtain ⟨hsf, hbf⟩ : (∀ μ x', (T.L : ℝ) ^ (T.toDomSeq).sc y' ≤ (dinf x' y' : ℝ) →
      Pi.single (M := fun _ : Fin 4 => Site (SequenceAverages.N0 T) → Mat) ν w μ x' = 0) ∧
      ∀ μ x', hs (Pi.single (M := fun _ : Fin 4 => Site (SequenceAverages.N0 T) → Mat) ν w μ x') ≤ Λ := by
    refine ⟨fun μ x' hx' => ?_, fun μ x' => ?_⟩
    · rcases eq_or_ne μ ν with rfl | hne
      · rw [Pi.single_eq_same]; exact hws x' hx'
      · rw [Pi.single_eq_of_ne hne]; rfl
    · rcases eq_or_ne μ ν with rfl | hne
      · rw [Pi.single_eq_same]; exact hwb x'
      · rw [Pi.single_eq_of_ne hne]; simp only [Pi.zero_apply, RegularAverages.hs_zero']; exact hΛ
  have hmf : ∀ μ (a b : Site (SequenceAverages.N0 T)), (d1 a b : ℝ) ≤ (T.L : ℝ) ^ (T.toDomSeq).sc y' →
      hs (Pi.single (M := fun _ : Fin 4 => Site (SequenceAverages.N0 T) → Mat) ν w μ a -
        Pi.single (M := fun _ : Fin 4 => Site (SequenceAverages.N0 T) → Mat) ν w μ b) ≤
        Λm * ((d1 a b : ℝ) / (T.L : ℝ) ^ (T.toDomSeq).sc y') ^ β := fun μ a b hab => by
    rcases eq_or_ne μ ν with rfl | hne
    · rw [Pi.single_eq_same]; exact hwm a b hab
    · rw [Pi.single_eq_of_ne hne]
      simp only [Pi.zero_apply, sub_zero, RegularAverages.hs_zero']; positivity
  -- the bound of the forward difference on the result, at every block
  have hfw : ∀ y₁ ∈ detB T.toDomSeq, ∀ x₁ ∈ Blk T.toDomSeq ((T.toDomSeq).sc y₁) y₁,
      hs (Dfw 1 (cfgX X) κ (Gp' T.toDomSeq (cfgX X) W ΩD (Dd b' (cfgX X) ν w)) x₁) ≤
        (NW T * (SFBHyp.C2nd T N 1 δ (Csc T N) (4 * N * (T.L : ℝ) ^ 4) α₁ β *
            Real.exp (7 / 8 * δ * (16 * (T.L : ℝ) ^ 2 + T.L)) * (Lw T α₁ Λ Λm + 2 * Λ)) +
          SFBHyp.C2nd T N 1 δ (Csc T N) (4 * N * (T.L : ℝ) ^ 4) α₁ β * (Λm + Λ)) *
          Real.exp (-(7 / 8 * δ * T.dF y₁ y')) := by
    intro y₁ hy₁ x₁ hx₁
    have hE := (Real.exp_pos (-(7 / 8 * δ * T.dF y₁ y'))).le
    cases b'
    · rw [Dd_false, ← Ds1L_single]
      have h := sec_div H hy₁ hy' hx₁ (g := Pi.single (M := fun _ : Fin 4 => Site (SequenceAverages.N0 T) → Mat) ν w)
        hΛ hΛm hβ0 hβ1 hsf hbf hmf κ
      refine h.trans ?_
      have : 0 ≤ NW T * (SFBHyp.C2nd T N 1 δ (Csc T N) (4 * N * (T.L : ℝ) ^ 4) α₁ β *
          Real.exp (7 / 8 * δ * (16 * (T.L : ℝ) ^ 2 + T.L)) * (Lw T α₁ Λ Λm + 2 * Λ)) := by positivity
      nlinarith
    · have e : Dfw 1 (cfgX X) ν w = fun z => ∑ μ, Dfw 1 (cfgX X) μ
          (Pi.single (M := fun _ : Fin 4 => Site (SequenceAverages.N0 T) → Mat) ν w μ) z :=
        (sum_Dfw_single (cfgX X) ν w).symm
      rw [Dd_true, e]
      have h := sec_fw H hy₁ hx₁ (lam := Pi.single (M := fun _ : Fin 4 => Site (SequenceAverages.N0 T) → Mat) ν w)
        hΛ hΛm hβ0 hβ1 hsf hbf hmf κ
      refine h.trans ?_
      have : 0 ≤ SFBHyp.C2nd T N 1 δ (Csc T N) (4 * N * (T.L : ℝ) ^ 4) α₁ β * (Λm + Λ) := by positivity
      have e : NW T * (SFBHyp.C2nd T N 1 δ (Csc T N) (4 * N * (T.L : ℝ) ^ 4) α₁ β *
          (Real.exp (7 / 8 * δ * (16 * (T.L : ℝ) ^ 2 + T.L)) * Real.exp (-(7 / 8 * δ * T.dF y₁ y'))) *
            (Lw T α₁ Λ Λm + 2 * Λ)) =
          NW T * (SFBHyp.C2nd T N 1 δ (Csc T N) (4 * N * (T.L : ℝ) ^ 4) α₁ β *
            Real.exp (7 / 8 * δ * (16 * (T.L : ℝ) ^ 2 + T.L)) * (Lw T α₁ Λ Λm + 2 * Λ)) *
            Real.exp (-(7 / 8 * δ * T.dF y₁ y')) := by ring
      rw [e]
      nlinarith
  unfold KDV1
  cases b
  · rw [Dd_false]
    have h := bw_of_fw_hs T hRM1 hδ.le 1 (cfgX X) (fun μ x Z => H.hs_Ad_bw μ x Z) _ κ hfw hy hx
    refine h.trans (le_of_eq ?_)
    ring
  · rw [Dd_true]
    have h := hfw y hy x hx
    refine h.trans ?_
    have hE1 : (1 : ℝ) ≤ 2 * Real.exp (7 / 8 * δ * (T.L + 4)) := by
      have := Real.one_le_exp (by positivity : (0 : ℝ) ≤ 7 / 8 * δ * (T.L + 4)); linarith
    have hX : 0 ≤ (NW T * (SFBHyp.C2nd T N 1 δ (Csc T N) (4 * N * (T.L : ℝ) ^ 4) α₁ β *
          Real.exp (7 / 8 * δ * (16 * (T.L : ℝ) ^ 2 + T.L)) * (Lw T α₁ Λ Λm + 2 * Λ)) +
        SFBHyp.C2nd T N 1 δ (Csc T N) (4 * N * (T.L : ℝ) ^ 4) α₁ β * (Λm + Λ)) *
        Real.exp (-(7 / 8 * δ * T.dF y y')) := by positivity
    calc _ ≤ 1 * ((NW T * (SFBHyp.C2nd T N 1 δ (Csc T N) (4 * N * (T.L : ℝ) ^ 4) α₁ β *
          Real.exp (7 / 8 * δ * (16 * (T.L : ℝ) ^ 2 + T.L)) * (Lw T α₁ Λ Λm + 2 * Λ)) +
        SFBHyp.C2nd T N 1 δ (Csc T N) (4 * N * (T.L : ℝ) ^ 4) α₁ β * (Λm + Λ)) *
        Real.exp (-(7 / 8 * δ * T.dF y y'))) := by rw [one_mul]
      _ ≤ 2 * Real.exp (7 / 8 * δ * (T.L + 4)) * ((NW T * (SFBHyp.C2nd T N 1 δ (Csc T N) (4 * N * (T.L : ℝ) ^ 4) α₁ β *
          Real.exp (7 / 8 * δ * (16 * (T.L : ℝ) ^ 2 + T.L)) * (Lw T α₁ Λ Λm + 2 * Λ)) +
        SFBHyp.C2nd T N 1 δ (Csc T N) (4 * N * (T.L : ℝ) ^ 4) α₁ β * (Λm + Λ)) *
        Real.exp (-(7 / 8 * δ * T.dF y y'))) := mul_le_mul_of_nonneg_right hE1 hX
      _ = _ := by ring

end Frame

end WalkLocal
end CoreLean

end
