module

public import CoreLean.WalkProductDist
public import CoreLean.WalkNeighbourCount
public import CoreLean.BlockExtensionScales

@[expose] public section

/-! # The count `N''` of the enlarged cubes meeting an enlarged cube

BALABAN_CORE.tex, the count before `lem:walk-expansion-product` (l. 9776): with the separation `27M/M_w ≥ 27(20 + 2R_W)L`
of `def:parameter-operators`(i), a cube `□̃^{r+4}` (`r ≤ R_W`) lies in `Ω_{j-1}` and has no point in `Ω_{j+2}`, so two
enlarged cubes which meet have scales differing by at most `2` (`enl_meet_scales`); the centre of the second lies within
`(r + 5)M_wa_j + (r' + 5)M_wa_{j'}` of that of the first, which leaves at most `(2(2R_W + 10)L² + 1)⁴` corners of
`π^{M_w}_{j'}` for each of the at most five scales `j'` and each radius `r' ≤ R_W` (`card_meet_le`):
`N'' = 5(R_W + 1)(2(2R_W + 10)L² + 1)⁴`. -/

open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean
namespace WalkFamilies

open Lattices SeqDom SequenceAverages WalkBridge WalkLocal PartitionUnity

/-- **The points within `ρs_j` of the centre of a cube of `𝒟_j` lie in `Ω_{j-1}`** if `R ≥ (ρ + 1)L` (the argument of
`near_mem_prev`). -/
lemma near_mem_prev_gen {S : SeqDom} {ρ : ℝ} (hρR : (ρ + 1) * S.L ≤ (S.R : ℝ)) {j : ℕ} {c : Tor (ellT S.L S.mT)}
    (hW : IsWalkCube S j c) (hj1 : 1 ≤ j) {y : Tor (ellT S.L S.mT)} (hy : dist y c ≤ ρ * sM S j) :
    y ∈ S.Ω (j - 1) := by
  by_contra hyn
  obtain ⟨G, -, hGc, hGΩ, -⟩ := hW.cellb
  rcases Nat.eq_zero_or_pos (j - 1) with h0 | h0
  · rw [h0, S.Ω_zero] at hyn; exact hyn trivial
  have hGG : G ∈ cell (sM S j) G := mem_cell.2 (by rw [sub_self, norm_zero]; exact (div_pos (sM_pos j) two_pos).le)
  have hGj : G ∈ S.Ω (j - 1 + 1) := by rw [Nat.sub_add_cancel hj1]; exact hGΩ hGG
  have hs := S.sep (j - 1) h0 (by have := hW.hj; omega) ⟨y, hyn⟩ ⟨G, hGj⟩
  have hd := setDist_le (A := (S.Ω (j - 1))ᶜ) (B := S.Ω (j - 1 + 1)) hyn hGj
  have hdG : dist G c ≤ sM S j := Metric.mem_closedBall.1 (hGc hGG)
  have hyG : dist y G ≤ (ρ + 1) * sM S j := by
    calc dist y G ≤ dist y c + dist G c := dist_triangle_right _ _ _
      _ ≤ (ρ + 1) * sM S j := by linarith
  have hsc : sM S j = S.L * sM S (j - 1) := by
    conv_lhs => rw [show j = j - 1 + 1 by omega]
    exact sM_succ (j - 1)
  have hpos := sM_pos (S := S) (j - 1)
  have e : ((S.R * S.L ^ S.mM : ℕ) : ℝ) * sp S.L S.k (j - 1) = S.R * sM S (j - 1) := by
    simp only [sM]; push_cast; ring
  rw [e] at hs
  have h1 : (ρ + 1) * sM S j = ((ρ + 1) * S.L) * sM S (j - 1) := by rw [hsc]; ring
  have h2 : ((ρ + 1) * S.L) * sM S (j - 1) ≤ S.R * sM S (j - 1) := mul_le_mul_of_nonneg_right hρR hpos.le
  linarith

variable {S : SeqDom} {hM : 12 ≤ S.L ^ S.mM} {hR : 12 * S.L ≤ S.R}
variable {ΩD : Set (Tor (ellT S.L S.mT))} (hD : GridDirichlet S hM hR ΩD) {RW : ℕ}

include hD in
/-- **Two enlarged cubes `□̃^{r+4}`, `□̃'^{r'+4}` (`r, r' ≤ R_W`) which meet have scales differing by at most `2`.** -/
lemma enl_meet_scales (hsep : 27 * ((20 + 2 * RW) * S.L) ≤ S.R) {q p : Cube S hM hR}
    (hq : (toDomainsDirichlet S hM hR hD).InD q) (hp : (toDomainsDirichlet S hM hR hD).InD p) {r r' : ℕ}
    (hr : r ≤ RW) (hr' : r' ≤ RW) {x : Site (SequenceAverages.N0 S)} (hxq : x ∈ enl q (r + 4))
    (hxp : x ∈ enl p (r' + 4)) : (p.1 : ℕ) ≤ q.1 + 2 ∧ (q.1 : ℕ) ≤ p.1 + 2 := by
  have hL1 : (1 : ℝ) ≤ S.L := by exact_mod_cast S.Lpos
  have hsepR : (27 * ((20 + 2 * RW) * S.L) : ℝ) ≤ S.R := by exact_mod_cast hsep
  have hRW : (r : ℝ) ≤ RW := by exact_mod_cast hr
  have hRW' : (r' : ℝ) ≤ RW := by exact_mod_cast hr'
  have hRW0 : (0 : ℝ) ≤ RW := Nat.cast_nonneg _
  -- the distances to the centres
  have dq : dist (S.ef x) (cubeC hM hR (q := q)) ≤ ((r : ℝ) + 5) * sM S q.1 := by
    have h : dist (S.ef x) (cubeC hM hR (q := q)) ≤ (((r + 4 : ℕ) : ℝ) + 1) * sM S q.1 := hxq
    push_cast at h; linarith
  have dp : dist (S.ef x) (cubeC hM hR (q := p)) ≤ ((r' : ℝ) + 5) * sM S p.1 := by
    have h : dist (S.ef x) (cubeC hM hR (q := p)) ≤ (((r' + 4 : ℕ) : ℝ) + 1) * sM S p.1 := hxp
    push_cast at h; linarith
  -- outside `Ω_{j+2}`
  have out : ∀ (b : Cube S hM hR), (toDomainsDirichlet S hM hR hD).InD b → ∀ (t : ℕ), t ≤ RW →
      dist (S.ef x) (cubeC hM hR (q := b)) ≤ ((t : ℝ) + 5) * sM S b.1 → S.ef x ∉ S.Ω ((b.1 : ℕ) + 2) := by
    intro b hb t ht h
    have ht' : (t : ℝ) ≤ RW := by exact_mod_cast ht
    exact near_not_mem_succ2_gen (ρ := (t : ℝ) + 5) (by nlinarith)
      (isWalkCube_of_InD hM hR (inD_of_inDdir S hM hR hD hb)) h
  -- inside `Ω_{j-1}`
  have inn : ∀ (b : Cube S hM hR), (toDomainsDirichlet S hM hR hD).InD b → ∀ (t : ℕ), t ≤ RW → 1 ≤ (b.1 : ℕ) →
      dist (S.ef x) (cubeC hM hR (q := b)) ≤ ((t : ℝ) + 5) * sM S b.1 → S.ef x ∈ S.Ω ((b.1 : ℕ) - 1) := by
    intro b hb t ht h1 h
    have ht' : (t : ℝ) ≤ RW := by exact_mod_cast ht
    exact near_mem_prev_gen (ρ := (t : ℝ) + 5) (by nlinarith)
      (isWalkCube_of_InD hM hR (inD_of_inDdir S hM hR hD hb)) h1 h
  constructor
  · by_contra h
    exact out q hq r hr dq (S.Ω_anti (by omega) (inn p hp r' hr' (by omega) dp))
  · by_contra h
    exact out p hp r' hr' dp (S.Ω_anti (by omega) (inn q hq r hr (by omega) dq))

open Classical in
include hD in
/-- **The count `N''`**: for a cube `□` of `𝒟` and `r ≤ R_W`, the pairs `(□', r')`, `r' ≤ R_W`, with `□̃^{r+4}` and `□̃'^{r'+4}`
meeting are at most `5(R_W + 1)(2(2R_W + 10)L² + 1)⁴`. -/
theorem card_meet_le (hsep : 27 * ((20 + 2 * RW) * S.L) ≤ S.R) {q : Cube S hM hR}
    (hq : (toDomainsDirichlet S hM hR hD).InD q) {r : ℕ} (hr : r ≤ RW) :
    (Finset.univ.filter fun pr : Cube S hM hR × Fin (RW + 1) =>
      (toDomainsDirichlet S hM hR hD).InD pr.1 ∧ ∃ x, x ∈ enl q (r + 4) ∧ x ∈ enl pr.1 (pr.2 + 4)).card ≤
      5 * (RW + 1) * (2 * (2 * RW + 10) * S.L ^ 2 + 1) ^ 4 := by
  let T := WalkBridge.toScales S hM hR
  let j := (q.1 : ℕ)
  let K := 2 * (2 * RW + 10) * S.L ^ 2 + 1
  let A := Finset.univ.filter fun i : Fin (T.k + 1) => (i : ℕ) ≤ j + 2 ∧ j ≤ (i : ℕ) + 2
  let u := cen (T.s j) q.2
  let F (i : Fin (T.k + 1)) := Fintype.piFinset fun μ : Fin 4 =>
    Finset.univ.filter fun m : ZMod (T.P i) =>
      |rep T.hℓ (u μ - corner (T.s i) m)| ≤ ((r : ℝ) + 5) * T.s j + ((RW : ℝ) + 5) * T.s i
  -- the cubes which can meet
  have hsub : (Finset.univ.filter fun pr : Cube S hM hR × Fin (RW + 1) =>
      (toDomainsDirichlet S hM hR hD).InD pr.1 ∧ ∃ x, x ∈ enl q (r + 4) ∧ x ∈ enl pr.1 (pr.2 + 4)) ⊆
      (A.sigma F) ×ˢ (Finset.univ : Finset (Fin (RW + 1))) := by
    rintro ⟨p, t⟩ hpt
    obtain ⟨-, hp, x, hxq, hxp⟩ := Finset.mem_filter.mp hpt
    have ht : (t : ℕ) ≤ RW := Nat.lt_succ_iff.mp t.2
    have hs := enl_meet_scales hD hsep hq hp hr ht hxq hxp
    refine Finset.mem_product.mpr ⟨Finset.mem_sigma.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hs.1, hs.2⟩,
      ?_⟩, Finset.mem_univ _⟩
    dsimp only [F]
    rw [Fintype.mem_piFinset]
    intro μ
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
    have dq : dist (S.ef x) (cubeC hM hR (q := q)) ≤ ((r : ℝ) + 5) * sM S q.1 := by
      have h : dist (S.ef x) (cubeC hM hR (q := q)) ≤ (((r + 4 : ℕ) : ℝ) + 1) * sM S q.1 := hxq
      push_cast at h; linarith
    have dp : dist (S.ef x) (cubeC hM hR (q := p)) ≤ ((RW : ℝ) + 5) * sM S p.1 := by
      have h : dist (S.ef x) (cubeC hM hR (q := p)) ≤ ((((t : ℕ) + 4 : ℕ) : ℝ) + 1) * sM S p.1 := hxp
      have ht' : ((t : ℕ) : ℝ) ≤ RW := by exact_mod_cast ht
      have hs0 := sM_pos (S := S) p.1
      push_cast at h; nlinarith
    have hd : dist (cubeC hM hR (q := q)) (cubeC hM hR (q := p)) ≤
        ((r : ℝ) + 5) * sM S q.1 + ((RW : ℝ) + 5) * sM S p.1 :=
      (dist_triangle_left _ _ (S.ef x)).trans (add_le_add dq dp)
    have hd' : dT T.hℓ u (cen (T.s p.1) p.2) ≤ ((r : ℝ) + 5) * T.s j + ((RW : ℝ) + 5) * T.s p.1 := by
      rw [dT_eq, ← dist_eq_norm]
      exact hd
    exact (le_dT T.hℓ u (cen (T.s p.1) p.2) μ).trans hd'
  -- the scales: at most five
  have hA : A.card ≤ 5 := by
    have hinj : Set.InjOn (fun i : Fin (T.k + 1) => (i : ℕ)) (A : Set (Fin (T.k + 1))) :=
      fun a _ b _ h => Fin.ext h
    have hmap : A.image (fun i : Fin (T.k + 1) => (i : ℕ)) ⊆ Finset.Icc (j - 2) (j + 2) := by
      intro n hn
      obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hn
      have := (Finset.mem_filter.mp hi).2
      exact Finset.mem_Icc.mpr ⟨by omega, this.1⟩
    rw [← Finset.card_image_of_injOn hinj]
    refine (Finset.card_le_card hmap).trans ?_
    rw [Nat.card_Icc]
    omega
  -- the corners at one scale
  have hF : ∀ i ∈ A, (F i).card ≤ K ^ 4 := by
    intro i hi
    have hh := (Finset.mem_filter.mp hi).2
    dsimp only [F]
    rw [Fintype.card_piFinset]
    have : NeZero (T.P i) := ⟨by have := T.hP2 i; omega⟩
    have hsi := T.s_pos i
    have hsj : T.s j ≤ (S.L : ℝ) ^ 2 * T.s i := by
      have hL1 : (1 : ℝ) ≤ S.L := by exact_mod_cast S.Lpos
      have hjle : j ≤ (i : ℕ) + 2 := hh.2
      calc T.s j ≤ T.s ((i : ℕ) + 2) := T.s_mono (by omega)
        _ = (S.L : ℝ) ^ 2 * T.s i := by
          rw [show (i : ℕ) + 2 = (i : ℕ) + 1 + 1 by rfl, T.hsL, T.hsL]
          have hTL : ((T.L : ℕ) : ℝ) = (S.L : ℝ) := rfl
          rw [hTL]; ring
    have hWidth : 2 * (((r : ℝ) + 5) * T.s j + ((RW : ℝ) + 5) * T.s i) / T.s i < (K : ℝ) := by
      rw [div_lt_iff₀ hsi]
      have hrR : (r : ℝ) ≤ RW := by exact_mod_cast hr
      have hL1 : (1 : ℝ) ≤ S.L := by exact_mod_cast S.Lpos
      have hL2 : (1 : ℝ) ≤ (S.L : ℝ) ^ 2 := one_le_pow₀ hL1
      have hRW0 : (0 : ℝ) ≤ RW := Nat.cast_nonneg _
      have h1 : ((r : ℝ) + 5) * T.s j ≤ ((RW : ℝ) + 5) * ((S.L : ℝ) ^ 2 * T.s i) :=
        mul_le_mul (by linarith) hsj (T.s_pos j).le (by linarith)
      have h2 : ((RW : ℝ) + 5) * T.s i ≤ ((RW : ℝ) + 5) * ((S.L : ℝ) ^ 2 * T.s i) :=
        mul_le_mul_of_nonneg_left (le_mul_of_one_le_left hsi.le hL2) (by linarith)
      have hK : (K : ℝ) = 2 * (2 * (RW : ℝ) + 10) * (S.L : ℝ) ^ 2 + 1 := by
        simp only [K]; push_cast; ring
      rw [hK]
      nlinarith
    calc ∏ μ : Fin 4, _ ≤ ∏ _μ : Fin 4, K :=
          Finset.prod_le_prod' fun _ _ => card_grid_corners_le T.hℓ hsi (T.hP' i) hWidth
      _ = K ^ 4 := by simp
  refine (Finset.card_le_card hsub).trans ?_
  rw [Finset.card_product, Finset.card_sigma, Finset.card_univ, Fintype.card_fin]
  calc (∑ i ∈ A, (F i).card) * (RW + 1) ≤ (A.card * K ^ 4) * (RW + 1) := by
        gcongr
        exact Finset.sum_le_card_nsmul _ _ _ hF |>.trans (by simp)
    _ ≤ (5 * K ^ 4) * (RW + 1) := by gcongr
    _ = 5 * (RW + 1) * K ^ 4 := by ring

end WalkFamilies
end CoreLean

end
