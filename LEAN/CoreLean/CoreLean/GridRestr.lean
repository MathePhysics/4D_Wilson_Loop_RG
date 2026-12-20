import CoreLean.GridSBI3
import CoreLean.SBW54

/-! # The restrictions to the blocks of the points of `𝐁` near a cube under grid maps

The block centres of the walk sequence are carried by `τ` where the centre lies in `X` (`WGrid.bc_map`); the
restrictions `optR` to the blocks of the points of `𝐁` with `χ_□ ≠ 0`, with `χ_□ = 0`, and with `h_□ ≠ 0` commute with
the transport on `X` for a good cube (`WGrid.optR_Yin`, `optR_Yout`, `optR_Yh`). -/

open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean
namespace GridMaps

open Lattices WalkLocal WalkFamilies WalkBridge PartitionUnity RetainedUnit LatticePaths SmallFieldDecay
  CompressedInverse SmallFieldBlocks Blocks SequenceIndex

variable {N : ℕ}

/-- The distance of a site from its block centre (as `GU1.dist_bc_lt`). -/
lemma dist_bc_lt' (S : SeqDom) (z : Site (SequenceAverages.N0 S)) :
    dist (S.ef (bc S.toDomSeq z)) (S.ef z) < (S.L : ℝ) ^ S.toDomSeq.sc z * SequenceAverages.a0 S := by
  have hzb := SFBounds.mem_blk_bc S z
  have hscy' : S.toDomSeq.sc (bc S.toDomSeq z) = S.toDomSeq.sc z :=
    (SFBounds.sc_of_mem_blk S (SFBounds.bc_mem_detB S z) hzb).symm
  have hd1 := SFBounds.dinf_lt_of_blk S hzb
  rw [← hscy', dist_eq_norm]
  show ‖emb S.L S.k S.mT (bc S.toDomSeq z) - emb S.L S.k S.mT z‖ < _
  rw [norm_emb_sub S.Lpos (SequenceAverages.N0_eq S), Blocks.dinf_comm]
  exact mul_lt_mul_of_pos_right hd1 (eta_pos S.Lpos)

/-- **A step between a site and its block centre moves by one enlargement.** -/
lemma enl_bc_step {S : SeqDom} {hM : 12 ≤ S.L ^ S.mM} {hR : 12 * S.L ≤ S.R} (c : Cube S hM hR) (r : ℕ)
    (y : Site (SequenceAverages.N0 S)) (hd : dist (S.ef (bc S.toDomSeq y)) (S.ef y) ≤ sM S c.1) :
    (y ∈ enl c r → bc S.toDomSeq y ∈ enl c (r + 1)) ∧ (bc S.toDomSeq y ∈ enl c r → y ∈ enl c (r + 1)) := by
  have hmem : ∀ z (s : ℕ), z ∈ enl c s ↔ dist (S.ef z) (cubeC hM hR (q := c)) ≤ ((s : ℝ) + 1) * sM S c.1 :=
    fun z s => Iff.rfl
  refine ⟨fun h => ?_, fun h => ?_⟩
  · rw [hmem] at h ⊢
    have := dist_triangle (S.ef (bc S.toDomSeq y)) (S.ef y) (cubeC hM hR (q := c))
    push_cast
    linarith
  · rw [hmem] at h ⊢
    have := dist_triangle (S.ef y) (S.ef (bc S.toDomSeq y)) (cubeC hM hR (q := c))
    rw [dist_comm] at hd
    push_cast
    linarith

namespace WGrid

variable (G : WGrid)

/-- **The block centres of the walk sequences are carried by `τ`** at a site of `X` whose centre lies in `X`. -/
lemma bc_map {x : Site (SequenceAverages.N0 G.T)} (hx : x ∈ G.X) (hb : bc G.T.toDomSeq x ∈ G.X) :
    bc G.T'.toDomSeq (G.τ.map x) = G.τ.map (bc G.T.toDomSeq x) := by
  have hkT : G.n ≤ G.T.k := by have := G.hjk; show G.n ≤ G.S.k; omega
  have hkT' : G.n ≤ G.T'.k := by have := G.hjk; have := G.hk; show G.n ≤ G.S'.k; omega
  have hsc : G.T.toDomSeq.sc x ≤ G.n := sc_walkSeq_le G.S G.mw G.hmw G.hC x
  have hodd : 2 * half G.T.L (G.T.toDomSeq.sc x) + 1 = G.T.L ^ G.T.toDomSeq.sc x := two_half_add_one G.T.L_odd _
  have hN := G.hsm40
  have hLn : G.T.L ^ G.T.toDomSeq.sc x ≤ G.S.L ^ (G.mw + G.n) := Nat.pow_le_pow_right G.S.Lpos (by omega)
  have hN' : 40 * G.T.L ^ G.T.toDomSeq.sc x < SequenceAverages.N0 G.T := by
    show 40 * G.T.L ^ G.T.toDomSeq.sc x < SequenceAverages.N0 (walkSeq G.S G.n G.mw G.hmw G.hC); omega
  have hdM : G.T.L ^ G.T.toDomSeq.sc x ∣ G.T.L ^ (G.T.mM + G.n + 1) := pow_dvd_pow _ (by omega)
  have hNk : G.T.L ^ G.T.k ∣ SequenceAverages.N0 G.T := by
    rw [SequenceAverages.N0_eq]; exact Dvd.dvd.mul_left (pow_dvd_pow _ (Nat.le_add_left _ _)) _
  have hNk' : G.T.L ^ G.T'.k ∣ SequenceAverages.N0 G.T' := by
    rw [SequenceAverages.N0_eq, show G.T'.L = G.T.L from G.hL]
    exact Dvd.dvd.mul_left (pow_dvd_pow _ (Nat.le_add_left _ _)) _
  have hdN : G.T.L ^ G.T.toDomSeq.sc x ∣ SequenceAverages.N0 G.T := (pow_dvd_pow _ (by omega)).trans hNk
  have hdN' : G.T.L ^ G.T.toDomSeq.sc x ∣ SequenceAverages.N0 G.T' := (pow_dvd_pow _ (by omega)).trans hNk'
  have hhN : 2 * (half G.T.L (G.T.toDomSeq.sc x) : ℤ) < (SequenceAverages.N0 G.T : ℤ) := by
    have : 2 * half G.T.L (G.T.toDomSeq.sc x) < SequenceAverages.N0 G.T := by omega
    exact_mod_cast this
  exact (G.τ.bc_map G.hk G.hL G.hcorr hx hdM hdN hdN' hhN hb).symm

/-- The level and the reference sites of a good cube. -/
lemma good_facts {q : Cube G.T G.hM G.hR} (hq : G.Good q) :
    (q.1 : ℕ) ≤ G.n ∧ refSite (N := SequenceAverages.N0 G.T) G.T.L G.T.mM q.1 q.2 ∈ G.X ∧
      ciSite (T := G.T) (hM := G.hM) (hR := G.hR) q ∈ G.X :=
  ⟨G.good_level hq, hq.2 (refSite_mem_enl q 9), hq.2 (ciSite_mem_enl q 9)⟩

/-- The distance of a site of the first walk sequence of the scale at most `q + 1` from its centre is at most `Ma_q`. -/
lemma dist_bc_T (q : Cube G.T G.hM G.hR) {z : Site (SequenceAverages.N0 G.T)}
    (hz : G.T.toDomSeq.sc z ≤ (q.1 : ℕ) + 1) :
    dist (G.T.ef (bc G.T.toDomSeq z)) (G.T.ef z) ≤ sM G.T q.1 := by
  have h1 := dist_bc_lt' G.T z
  have ha := SequenceAverages.a0_pos G.T
  have hL1 : (1 : ℝ) ≤ (G.T.L : ℝ) := by exact_mod_cast G.T.Lpos
  have hm1 : 1 ≤ G.T.mM := by have := G.hmw4; show 1 ≤ G.mw; omega
  have hLm : (G.T.L : ℝ) ≤ ((G.T.L ^ G.T.mM : ℕ) : ℝ) := by
    exact_mod_cast (pow_one G.T.L).symm.le.trans (Nat.pow_le_pow_right G.T.Lpos hm1)
  have h2 : (G.T.L : ℝ) ^ G.T.toDomSeq.sc z ≤ (G.T.L : ℝ) ^ ((q.1 : ℕ) + 1) := pow_le_pow_right₀ hL1 hz
  have hsp : sp G.T.L G.T.k q.1 = (G.T.L : ℝ) ^ (q.1 : ℕ) * SequenceAverages.a0 G.T := by
    simp [sp, SequenceAverages.a0]
  have h3 : sM G.T q.1 = ((G.T.L ^ G.T.mM : ℕ) : ℝ) * ((G.T.L : ℝ) ^ (q.1 : ℕ) * SequenceAverages.a0 G.T) := by
    rw [← hsp]; rfl
  rw [h3]
  have h5 : 0 ≤ (G.T.L : ℝ) ^ (q.1 : ℕ) * SequenceAverages.a0 G.T := by positivity
  have e : (G.T.L : ℝ) ^ ((q.1 : ℕ) + 1) = (G.T.L : ℝ) ^ (q.1 : ℕ) * (G.T.L : ℝ) := pow_succ _ _
  have h6 : (G.T.L : ℝ) ^ G.T.toDomSeq.sc z * SequenceAverages.a0 G.T ≤
      ((G.T.L ^ G.T.mM : ℕ) : ℝ) * ((G.T.L : ℝ) ^ (q.1 : ℕ) * SequenceAverages.a0 G.T) := by
    calc (G.T.L : ℝ) ^ G.T.toDomSeq.sc z * SequenceAverages.a0 G.T
        ≤ (G.T.L : ℝ) ^ ((q.1 : ℕ) + 1) * SequenceAverages.a0 G.T := mul_le_mul_of_nonneg_right h2 ha.le
      _ = (G.T.L : ℝ) * ((G.T.L : ℝ) ^ (q.1 : ℕ) * SequenceAverages.a0 G.T) := by rw [e]; ring
      _ ≤ _ := mul_le_mul_of_nonneg_right hLm h5
  linarith

end WGrid

namespace WGrid

variable (G : WGrid)

/-- The distance of a site of the second walk sequence of the scale at most `q + 1` from its centre is at most `Ma_q`. -/
lemma dist_bc_T' (q : Cube G.T G.hM G.hR) {z : Site (SequenceAverages.N0 G.T')}
    (hz : G.T'.toDomSeq.sc z ≤ (q.1 : ℕ) + 1) :
    dist (G.T'.ef (bc G.T'.toDomSeq z)) (G.T'.ef z) ≤ sM G.T' (G.cm q).1 := by
  have h1 := dist_bc_lt' G.T' z
  have ha := SequenceAverages.a0_pos G.T'
  have hL1 : (1 : ℝ) ≤ (G.T'.L : ℝ) := by exact_mod_cast G.T'.Lpos
  have hm1 : 1 ≤ G.T'.mM := by have := G.hmw4; show 1 ≤ G.mw; omega
  have hLm : (G.T'.L : ℝ) ≤ ((G.T'.L ^ G.T'.mM : ℕ) : ℝ) := by
    exact_mod_cast (pow_one G.T'.L).symm.le.trans (Nat.pow_le_pow_right G.T'.Lpos hm1)
  have h2 : (G.T'.L : ℝ) ^ G.T'.toDomSeq.sc z ≤ (G.T'.L : ℝ) ^ ((q.1 : ℕ) + 1) := pow_le_pow_right₀ hL1 hz
  have hsp : sp G.T'.L G.T'.k q.1 = (G.T'.L : ℝ) ^ (q.1 : ℕ) * SequenceAverages.a0 G.T' := by
    simp [sp, SequenceAverages.a0]
  have h3 : sM G.T' (G.cm q).1 = ((G.T'.L ^ G.T'.mM : ℕ) : ℝ) * ((G.T'.L : ℝ) ^ (q.1 : ℕ) * SequenceAverages.a0 G.T') := by
    rw [← hsp]; rfl
  rw [h3]
  have h5 : 0 ≤ (G.T'.L : ℝ) ^ (q.1 : ℕ) * SequenceAverages.a0 G.T' := by positivity
  have e : (G.T'.L : ℝ) ^ ((q.1 : ℕ) + 1) = (G.T'.L : ℝ) ^ (q.1 : ℕ) * (G.T'.L : ℝ) := pow_succ _ _
  have h6 : (G.T'.L : ℝ) ^ G.T'.toDomSeq.sc z * SequenceAverages.a0 G.T' ≤
      ((G.T'.L ^ G.T'.mM : ℕ) : ℝ) * ((G.T'.L : ℝ) ^ (q.1 : ℕ) * SequenceAverages.a0 G.T') := by
    calc (G.T'.L : ℝ) ^ G.T'.toDomSeq.sc z * SequenceAverages.a0 G.T'
        ≤ (G.T'.L : ℝ) ^ ((q.1 : ℕ) + 1) * SequenceAverages.a0 G.T' := mul_le_mul_of_nonneg_right h2 ha.le
      _ = (G.T'.L : ℝ) * ((G.T'.L : ℝ) ^ (q.1 : ℕ) * SequenceAverages.a0 G.T') := by rw [e]; ring
      _ ≤ _ := mul_le_mul_of_nonneg_right hLm h5
  linarith

/-- **The centres of the blocks near a good cube correspond**: a site of `X` whose centre, or the centre of whose
image, lies in `□̃^r`, `r ≤ 6`, has its centre in `X`, carried by `τ`. -/
lemma bc_near {q : Cube G.T G.hM G.hR} (hq : G.Good q) {x : Site (SequenceAverages.N0 G.T)} (hx : x ∈ G.X) {r : ℕ}
    (hr : r ≤ 6) (h : bc G.T.toDomSeq x ∈ enl q r ∨ bc G.T'.toDomSeq (G.τ.map x) ∈ enl (G.cm q) r) :
    bc G.T.toDomSeq x ∈ G.X ∧ bc G.T'.toDomSeq (G.τ.map x) = G.τ.map (bc G.T.toDomSeq x) := by
  obtain ⟨hqn, href, hci⟩ := G.good_facts hq
  have hbX : bc G.T.toDomSeq x ∈ G.X := by
    rcases h with h | h
    · exact hq.2 (enl_mono q (by omega) h)
    · -- the scale of `τx` is that of its centre, at most `q + 1` by `sc_le_of_near10`
      have hq' := G.cm_good hq
      have hd' : dist (G.T'.ef (bc G.T'.toDomSeq (G.τ.map x))) (cubeC G.hM' G.hR' (q := G.cm q)) <
          10 * sM G.T' (G.cm q).1 := by
        have h0 : dist (G.T'.ef (bc G.T'.toDomSeq (G.τ.map x))) (cubeC G.hM' G.hR' (q := G.cm q)) ≤
            ((r : ℝ) + 1) * sM G.T' (G.cm q).1 := h
        have hs := sM_pos (S := G.T') (G.cm q).1
        have hr6 : (r : ℝ) ≤ 6 := by exact_mod_cast hr
        nlinarith
      have hscb := sc_le_of_near10 G.hD' hq'.1 hd'
      have hscx' : G.T'.toDomSeq.sc (G.τ.map x) ≤ (q.1 : ℕ) + 1 := by
        rw [SFBounds.sc_of_mem_blk G.T' (SFBounds.bc_mem_detB G.T' _) (SFBounds.mem_blk_bc G.T' _)]
        exact hscb
      have h1 := (enl_bc_step (G.cm q) r (G.τ.map x) (G.dist_bc_T' q hscx')).2 h
      have h2 := (G.τ.mem_enl_map G.hk G.hL rfl q (by omega) href hci (r + 1) hx).2 h1
      have hscx : G.T.toDomSeq.sc x ≤ (q.1 : ℕ) + 1 := by
        rw [← G.sc_X hx]; exact hscx'
      exact hq.2 (enl_mono q (by omega) ((enl_bc_step q (r + 1) x (G.dist_bc_T q hscx)).1 h2))
  exact ⟨hbX, G.bc_map hx hbX⟩

/-- `χ_□ ≠ 0` at the sites of `□̃¹` only. -/
lemma chiC_ne_iff {S : SeqDom} {hM : 12 ≤ S.L ^ S.mM} {hR : 12 * S.L ≤ S.R} (q : Cube S hM hR)
    (y : Site (SequenceAverages.N0 S)) : chiC hM hR (q := q) y ≠ 0 ↔ y ∈ enl q 1 := by
  have hmem : y ∈ enl q 1 ↔ dist (S.ef y) (cubeC hM hR (q := q)) ≤ (((1 : ℕ) : ℝ) + 1) * sM S q.1 := Iff.rfl
  rw [hmem]
  unfold chiC
  push_cast
  rw [show (1 : ℝ) + 1 = 2 by norm_num]
  constructor
  · intro h
    by_contra h'
    exact h (ite_eq_right_of_eq_false _ _ (eq_false h'))
  · intro h
    rw [ite_eq_left_of_eq_true _ _ (eq_true h)]
    exact one_ne_zero

/-- **`χ_□ ≠ 0` at the block centres corresponds** for a good cube. -/
lemma chi_bc_iff {q : Cube G.T G.hM G.hR} (hq : G.Good q) {x : Site (SequenceAverages.N0 G.T)} (hx : x ∈ G.X) :
    chiC G.hM' G.hR' (q := G.cm q) (bc G.T'.toDomSeq (G.τ.map x)) ≠ 0 ↔
      chiC G.hM G.hR (q := q) (bc G.T.toDomSeq x) ≠ 0 := by
  obtain ⟨hqn, href, hci⟩ := G.good_facts hq
  rw [chiC_ne_iff, chiC_ne_iff]
  constructor
  · intro h
    obtain ⟨hbX, hb⟩ := G.bc_near hq hx (r := 1) (by norm_num) (Or.inr h)
    rw [hb] at h
    exact (G.τ.mem_enl_map G.hk G.hL rfl q (by omega) href hci 1 hbX).2 h
  · intro h
    obtain ⟨hbX, hb⟩ := G.bc_near hq hx (r := 1) (by norm_num) (Or.inl h)
    rw [hb]
    exact (G.τ.mem_enl_map G.hk G.hL rfl q (by omega) href hci 1 hbX).1 h

/-- **`h_□ ≠ 0` at the block centres corresponds** for a good cube, with the same values. -/
lemma h_bc_iff {q : Cube G.T G.hM G.hR} (hq : G.Good q) {x : Site (SequenceAverages.N0 G.T)} (hx : x ∈ G.X) :
    hWDir _ G.hM' G.hR' G.hD' (G.cm q) (bc G.T'.toDomSeq (G.τ.map x)) ≠ 0 ↔
      hWDir _ G.hM G.hR G.hD q (bc G.T.toDomSeq x) ≠ 0 := by
  obtain ⟨hqn, href, hci⟩ := G.good_facts hq
  have hbox : ∀ w : Fin 4 → ℤ, (∀ i, |w i| ≤ (G.ρB q.1 : ℤ)) →
      ofs (ciSite (T := G.T) (hM := G.hM) (hR := G.hR) q) w ∈ G.X := fun w hw => by
    have h10 := G.hρB10 _ hqn
    have hNB := G.hNB _ hqn
    have hT : (SequenceAverages.N0 G.T : ℤ) = (SequenceAverages.N0 (walkSeq G.S G.n G.mw G.hmw G.hC) : ℤ) := rfl
    have hP : ((G.T.L ^ (G.T.mM + (q.1 : ℕ)) : ℕ) : ℤ) = ((G.S.L ^ (G.mw + (q.1 : ℕ)) : ℕ) : ℤ) := rfl
    have hs : ∀ i, 2 * |w i| < (SequenceAverages.N0 G.T : ℤ) := fun i => by have := hw i; omega
    refine hq.2 ?_
    rw [mem_enl_iff_vma]
    intro ν
    rw [vma_ofs_sub _ w hs ν, hP]
    have := hw ν
    rw [abs_le] at this
    have e10 : ((9 + 1 : ℕ) : ℤ) = 10 := by norm_num
    rw [e10]
    have hP0 : (0 : ℤ) ≤ ((G.S.L ^ (G.mw + (q.1 : ℕ)) : ℕ) : ℤ) := by positivity
    constructor <;> omega
  have hmap : ∀ z ∈ G.X, hWDir _ G.hM G.hR G.hD q z ≠ 0 ∨ hWDir _ G.hM' G.hR' G.hD' (G.cm q) (G.τ.map z) ≠ 0 →
      hWDir _ G.hM' G.hR' G.hD' (G.cm q) (G.τ.map z) = hWDir _ G.hM G.hR G.hD q z := by
    intro z hzX hz
    have hze : z ∈ enl q 0 := by
      rcases hz with h1 | h1
      · exact hWDir_ne_enl G.hD q h1
      · exact (G.τ.mem_enl_map G.hk G.hL rfl q (by omega) href hci 0 hzX).2 (hWDir_ne_enl G.hD' _ h1)
    exact G.hpu q hq.1 hqn hbox z hzX hze
  constructor
  · intro h
    obtain ⟨hbX, hb⟩ := G.bc_near hq hx (r := 0) (by norm_num) (Or.inr (hWDir_ne_enl G.hD' _ h))
    rw [hb] at h
    rwa [← hmap _ hbX (Or.inr h)]
  · intro h
    obtain ⟨hbX, hb⟩ := G.bc_near hq hx (r := 0) (by norm_num) (Or.inl (hWDir_ne_enl G.hD q h))
    rw [hb, hmap _ hbX (Or.inl h)]
    exact h

end WGrid

/-- A site lies in the union of the blocks of a set of points of `𝐁` iff its centre does. -/
lemma mem_blocks_iff (S : SeqDom) (Ys : Set (Bp S)) (x : Site (SequenceAverages.N0 S)) :
    x ∈ (⋃ y ∈ Ys, (blockOf y : Set (Site (SequenceAverages.N0 S)))) ↔ bcB S x ∈ Ys := by
  constructor
  · intro h
    obtain ⟨y, hy, hxy⟩ := Set.mem_iUnion₂.1 h
    have e : bc S.toDomSeq x = y.1 := bc_of_mem_blk S.toDomSeq y.2 (Finset.mem_coe.1 hxy)
    have e' : bcB S x = y := Subtype.ext e
    rw [e']
    exact hy
  · intro h
    exact Set.mem_iUnion₂.2 ⟨bcB S x, h, Finset.mem_coe.2 (mem_blockOf_bcB x)⟩

/-- `optR` at a site. -/
lemma optR_some_apply (S : SeqDom) (Ys : Set (Bp S)) (f : Site (SequenceAverages.N0 S) → Matrix (Fin N) (Fin N) ℂ)
    (x : Site (SequenceAverages.N0 S)) [Decidable (bcB S x ∈ Ys)] :
    optR S N (some Ys) f x = if bcB S x ∈ Ys then f x else 0 := by
  classical
  show (if x ∈ (⋃ y ∈ Ys, (blockOf y : Set (Site (SequenceAverages.N0 S)))) then f x else 0) = _
  by_cases h : bcB S x ∈ Ys
  · rw [ite_eq_left_of_eq_true _ _ (eq_true ((mem_blocks_iff S Ys x).2 h)), ite_eq_left_of_eq_true _ _ (eq_true h)]
  · rw [ite_eq_right_of_eq_false _ _ (eq_false fun h' => h ((mem_blocks_iff S Ys x).1 h')),
      ite_eq_right_of_eq_false _ _ (eq_false h)]

namespace WGrid

variable (G : WGrid)

/-- **A restriction to the blocks of a set of points of `𝐁` commutes with the transport on `X`** when membership of the
centres corresponds at the sites of `X`. -/
lemma optR_transport_of {Ys : Set (Bp G.T)} {Ys' : Set (Bp G.T')}
    (hiff : ∀ x ∈ G.X, bcB G.T' (G.τ.map x) ∈ Ys' ↔ bcB G.T x ∈ Ys)
    (f : Site (SequenceAverages.N0 G.T) → Matrix (Fin N) (Fin N) ℂ) :
    optR G.T' N (some Ys') (G.τ.transportL G.X f) = G.τ.transportL G.X (optR G.T N (some Ys) f) := by
  classical
  funext y
  rw [optR_some_apply]
  by_cases hy : ∃ x, x ∈ G.X ∩ G.X ∧ G.τ.map x = y
  · obtain ⟨x, ⟨hxX, -⟩, rfl⟩ := hy
    rw [G.τ.transportL_map_mem _ hxX hxX, G.τ.transportL_map_mem _ hxX hxX, optR_some_apply]
    by_cases hb : bcB G.T x ∈ Ys
    · rw [ite_eq_left_of_eq_true _ _ (eq_true ((hiff x hxX).2 hb)), ite_eq_left_of_eq_true _ _ (eq_true hb)]
    · rw [ite_eq_right_of_eq_false _ _ (eq_false fun h => hb ((hiff x hxX).1 h)),
        ite_eq_right_of_eq_false _ _ (eq_false hb)]
  · rw [G.τ.transportL_nmem _ hy, G.τ.transportL_nmem _ hy, ite_self]

/-- **`1_{χ_□ ≠ 0}` on the blocks under the transport on `X`**, for a good cube. -/
lemma optR_Yin {q : Cube G.T G.hM G.hR} (hq : G.Good q) (f : Site (SequenceAverages.N0 G.T) → Matrix (Fin N) (Fin N) ℂ) :
    optR G.T' N (Yin (G.cm q)) (G.τ.transportL G.X f) = G.τ.transportL G.X (optR G.T N (Yin q) f) :=
  G.optR_transport_of (fun _ hx => G.chi_bc_iff hq hx) f

/-- **`1_{χ_□ = 0}` on the blocks under the transport on `X`**, for a good cube. -/
lemma optR_Yout {q : Cube G.T G.hM G.hR} (hq : G.Good q) (f : Site (SequenceAverages.N0 G.T) → Matrix (Fin N) (Fin N) ℂ) :
    optR G.T' N (Yout (G.cm q)) (G.τ.transportL G.X f) = G.τ.transportL G.X (optR G.T N (Yout q) f) :=
  G.optR_transport_of (fun x hx => by
    have h := G.chi_bc_iff hq hx
    show chiC G.hM' G.hR' (q := G.cm q) (bc G.T'.toDomSeq (G.τ.map x)) = 0 ↔
      chiC G.hM G.hR (q := q) (bc G.T.toDomSeq x) = 0
    exact ⟨fun h1 => by_contra fun h2 => h.2 h2 h1, fun h1 => by_contra fun h2 => h.1 h2 h1⟩) f

/-- **`1_{h_□ ≠ 0}` on the blocks under the transport on `X`**, for a good cube. -/
lemma optR_Yh {q : Cube G.T G.hM G.hR} (hq : G.Good q) (f : Site (SequenceAverages.N0 G.T) → Matrix (Fin N) (Fin N) ℂ) :
    optR G.T' N (Yh G.hD' (G.cm q)) (G.τ.transportL G.X f) = G.τ.transportL G.X (optR G.T N (Yh G.hD q) f) :=
  G.optR_transport_of (fun _ hx => G.h_bc_iff hq hx) f

end WGrid

end GridMaps
end CoreLean
