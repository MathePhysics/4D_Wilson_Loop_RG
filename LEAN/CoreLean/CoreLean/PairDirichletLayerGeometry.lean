module

public import CoreLean.PairDirichletLayerBlock
public import CoreLean.WalkBlockInvSum

@[expose] public section

/-! The finite summation bound for the supported scaled layer kernels. -/

namespace CoreLean.WalkLocal

open Lattices SeqDom SequenceIndex SequenceAverages SmallFieldBlocks SFBounds
  BlockFormDirichlet BlockFormDirichlet.LayerBump
open Finset

noncomputable section

variable {S : SeqDom}
local notation "Fine" => Site (SequenceAverages.N0 S)
local notation "RM" => ((S.R * S.L ^ S.mM : ℕ) : ℝ)

/-- The determining center used in the scaled layer entry estimate. -/
def layerInitialCenter (c : LBond S) : Bp S :=
  ⟨bc S.toDomSeq (initialFine S c), bc_mem_detB S (initialFine S c)⟩

private def layerEndpointBP (c : LBond S) : BPt S := by
  classical
  refine ⟨(c.scale, center S c), c.property.1, ⟨center_mem_layer S c, center_mem_lattice S c⟩, ?_⟩
  unfold center
  split_ifs
  · exact c.property.2.2.2.1
  · rw [SFBounds.bend_eq_step]
    exact c.property.2.2.2.2

private def layerAnchor (c : LBond S) : Bp S :=
  ⟨ptOfBP S (layerEndpointBP c), (ptOfBP_spec S (layerEndpointBP c)).choose⟩

private lemma layerAnchor_spec (c : LBond S) :
    toBP S (layerAnchor c).1 (layerAnchor c).2 = layerEndpointBP c :=
  (ptOfBP_spec S (layerEndpointBP c)).choose_spec

private lemma layerAnchor_scale (c : LBond S) : S.toDomSeq.sc (layerAnchor c).1 = c.scale :=
  congrArg (fun p : BPt S => p.1.1) (layerAnchor_spec c)

private lemma layerAnchor_ef (c : LBond S) : S.ef (layerAnchor c).1 = center S c :=
  congrArg (fun p : BPt S => p.1.2) (layerAnchor_spec c)

private lemma layerAnchor_eq_initial (c : LBond S) (h : c.1.2.1 ∈ S.Ω c.scale) :
    (layerAnchor c).1 = initialFine S c := by
  apply emb_injective S.Lpos (N0_eq S)
  change S.ef (layerAnchor c).1 = S.ef (initialFine S c)
  rw [layerAnchor_ef, ef_initialFine]
  simp [center, h]

private lemma layerAnchor_eq_terminal (c : LBond S) (h : c.1.2.1 ∉ S.Ω c.scale) :
    (layerAnchor c).1 = ynext S c.scale (initialFine S c) c.1.2.2 := by
  apply emb_injective S.Lpos (N0_eq S)
  change S.ef (layerAnchor c).1 = S.ef (ynext S c.scale (initialFine S c) c.1.2.2)
  rw [layerAnchor_ef, ef_ynext, ef_initialFine]
  simp [center, h, SeqDom.bend, SeqDom.shj]

lemma d1_ynext_le (j : ℕ) (z : Fine) (i : Fin 4) :
    Blocks.d1 (ynext S j z i) z ≤ S.L ^ j := by
  unfold Blocks.d1
  rw [Finset.sum_eq_single_of_mem i (Finset.mem_univ _)]
  · have h := Blocks.cd_intCast_le (N := SequenceAverages.N0 S) ((S.L ^ j : ℕ) : ℤ)
    simpa [ynext, unit, smul_eq_mul] using h
  · intro k _ hk
    simp [ynext, unit, hk, smul_eq_mul, Blocks.cd_zero]

private theorem layerAnchor_near (hRM : 2 * (S.L : ℝ) ≤ RM) (c : LBond S) :
    dB S (layerAnchor c) (layerInitialCenter c) ≤ S.L + 2 := by
  classical
  let z := initialFine S c
  have hEndpoints : S.dF (layerAnchor c).1 z ≤ S.L := by
    by_cases h : c.1.2.1 ∈ S.Ω c.scale
    · rw [layerAnchor_eq_initial c h]
      change S.dF z z ≤ _
      rw [S.dF_self]
      positivity
    · have ht := layerAnchor_eq_terminal c h
      have hd : Blocks.d1 (layerAnchor c).1 z ≤ S.L ^ c.scale := by
        rw [ht]
        exact d1_ynext_le c.scale z c.1.2.2
      have hnear : (Blocks.dinf (layerAnchor c).1 z : ℝ) < 2 * (S.L : ℝ)^S.toDomSeq.sc (layerAnchor c).1 := by
        rw [layerAnchor_scale]
        have hcmp : (Blocks.dinf (layerAnchor c).1 z : ℝ) ≤ (S.L : ℝ)^c.scale :=
          by exact_mod_cast (Blocks.dinf_le_d1 _ _).trans hd
        linarith only [hcmp, pow_pos (show (0 : ℝ) < S.L by exact_mod_cast S.Lpos) c.scale]
      refine (S.dF_le_near (c := 2) hRM (layerAnchor c).1 z hnear).trans ?_
      rw [layerAnchor_scale]
      have hL : (0 : ℝ) < S.L := by exact_mod_cast S.Lpos
      have hd' : (Blocks.d1 (layerAnchor c).1 z : ℝ) ≤ (S.L : ℝ) ^ c.scale := by exact_mod_cast hd
      apply (div_le_iff₀ (pow_pos hL _)).mpr
      refine hd'.trans ?_
      rw [← pow_succ']
      exact pow_le_pow_right₀ (by exact_mod_cast S.Lpos) (by omega)
  exact (S.dF_triangle (layerAnchor c).1 z (layerInitialCenter c).1).trans
    (add_le_add hEndpoints (dF_bc_le S z))

private def layerTag (c : LBond S) : Bp S × Bool × Fin 4 :=
  (layerAnchor c, fromTerminal S c, c.1.2.2)

private theorem layerTag_injective : Function.Injective (layerTag (S := S)) := by
  classical
  intro c p h
  have hCenter : layerAnchor c = layerAnchor p := congrArg Prod.fst h
  have hBP : layerEndpointBP c = layerEndpointBP p := by
    have h := congrArg (fun z : Bp S => toBP S z.1 z.2) hCenter
    simpa only [layerAnchor_spec] using h
  have hj : c.scale = p.scale := congrArg (fun q : BPt S => q.1.1) hBP
  have hEnd : center S c = center S p := congrArg (fun q : BPt S => q.1.2) hBP
  have hSide : fromTerminal S c = fromTerminal S p := congrArg (fun z => z.2.1) h
  have hi : c.1.2.2 = p.1.2.2 := congrArg (fun z => z.2.2) h
  have hstart : c.1.2.1 = p.1.2.1 := by
    by_cases hc : c.1.2.1 ∈ S.Ω c.scale
    · have hp : p.1.2.1 ∈ S.Ω p.scale := by
        by_contra hp
        simp [fromTerminal, hc, hp] at hSide
      simpa [center, hc, hp] using hEnd
    · have hp : p.1.2.1 ∉ S.Ω p.scale := by
        intro hp
        simp [fromTerminal, hc, hp] at hSide
      have he : S.bend c.scale c.1.2.1 c.1.2.2 = S.bend p.scale p.1.2.1 p.1.2.2 := by
        simpa only [center, ite_eq_right hc, ite_eq_right hp] using hEnd
      rw [SFBounds.bend_eq_step, SFBounds.bend_eq_step, hj, hi] at he
      exact add_right_cancel he
  exact Subtype.ext (Prod.ext hj (Prod.ext hstart hi))
-- Move the first-end center to the endpoint in its layer and use the eight direction/side tags.
/-- Exponential summation for the retained layer bonds with the
centers used by the physical kernel estimates. -/
theorem sum_retained_layer_exp
    (ΩD : Set (Tor (ellT S.L S.mT))) (hRM : 2 * (S.L : ℝ) ≤ RM)
    {r : ℝ} (hr : 0 < r) (hSum : (S.toContSeq).r1 1 r ≤ RM) (y : Bp S) :
    (∑ c : retainedLayerBonds S ΩD, Real.exp (-(r * dB S y (layerInitialCenter c.val)))) ≤
      8 * Real.exp (r * (S.L + 2)) * (S.toContSeq).c1 1 r := by
  classical
  let k (p : Bp S) := Real.exp (-(r * dB S y p))
  let C := Real.exp (r * (S.L + 2))
  have hk (p : Bp S) : 0 ≤ k p := (Real.exp_pos _).le
  have hterm (c : retainedLayerBonds S ΩD) :
      Real.exp (-(r * dB S y (layerInitialCenter c.val))) ≤ C * k (layerAnchor c.val) := by
    dsimp only [C, k]
    rw [← Real.exp_add]
    apply Real.exp_le_exp.mpr
    have hd := S.dF_triangle y.1 (layerInitialCenter c.val).1 (layerAnchor c.val).1
    have hb := layerAnchor_near hRM c.val
    rw [S.dF_comm (layerInitialCenter c.val).1 (layerAnchor c.val).1] at hd
    change dB S y (layerAnchor c.val) ≤ dB S y (layerInitialCenter c.val) +
      dB S (layerAnchor c.val) (layerInitialCenter c.val) at hd
    have h := mul_le_mul_of_nonneg_left (hd.trans (add_le_add (le_refl _) hb)) hr.le
    linarith
  let tag (c : retainedLayerBonds S ΩD) := layerTag c.val
  let f (q : Bp S × Bool × Fin 4) := k q.1
  have hInj : Function.Injective tag :=
    fun _ _ he => Subtype.ext (layerTag_injective he)
  have hBound : (∑ c : retainedLayerBonds S ΩD, k (layerAnchor c.val)) ≤
      ∑ q : Bp S × Bool × Fin 4, f q :=
    Finset.sum_le_sum_of_injOn tag hInj.injOn (fun _ _ => Finset.mem_univ _) (fun _ _ => le_rfl)
      (fun q _ _ => hk q.1)
  have hprod : (∑ q : Bp S × Bool × Fin 4, f q) = 8 * ∑ p : Bp S, k p := by
    rw [Fintype.sum_prod_type]
    simp only [f, Finset.sum_const, Finset.card_univ, Fintype.card_prod, Fintype.card_bool,
      Fintype.card_fin, nsmul_eq_mul, Nat.cast_mul, Nat.cast_ofNat]
    rw [Finset.mul_sum]
    norm_num
  calc
    _ ≤ ∑ c : retainedLayerBonds S ΩD, C * k (layerAnchor c.val) := Finset.sum_le_sum fun c _ => hterm c
    _ = C * ∑ c : retainedLayerBonds S ΩD, k (layerAnchor c.val) := (Finset.mul_sum _ _ _).symm
    _ ≤ C * (∑ q : Bp S × Bool × Fin 4, f q) := mul_le_mul_of_nonneg_left hBound (Real.exp_pos _).le
    _ = (8 * C) * ∑ p : Bp S, k p := by rw [hprod]; ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (sum_dB_le S hr hSum y) (by positivity)

end

end CoreLean.WalkLocal
