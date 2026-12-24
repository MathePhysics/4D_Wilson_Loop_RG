module

public import CoreLean.GridBIW1
public import CoreLean.GridU9
public import CoreLean.GridU12
public import CoreLean.GridU13

@[expose] public section

/-! # The unit terms of one cube under grid maps

At a cube with `CubeOK` and `□̃⁹ ⊆ X`, the multiplication by `h̄²_□` is carried at the image bonds and vanishes at the
bonds of the second setting which are not images (their first ends would lie in `(τ□)̃⁰ ⊆ τ(X)`, `h̄_hsq_zero`); at a
bond with `h̄_□ ≠ 0` the first end lies in `□̃⁰`, within `P` of the centre, where the hypotheses of `chat_tr`,
`ghat_tr`, `chatT_tr` hold (`lv_box`, `lv_small`, `lv_agree`, `room_near`, `nn_room`). So the terms
`h̄²_□Ĉ`, `h̄²_□Ĉᵀ`, and `h̄²_□(ĝ − R_{𝖻(𝒪)})` of `lem:unit-form-walks` are carried (`hchat_term`, `hchatT_term`,
`hghat_term`).
* `WGrid.hsq_lbMap`, `WGrid.hsq_nonimage`, `WGrid.chat_near`, `WGrid.hchat_term`. -/

open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean
namespace GridMaps

open Lattices WalkLocal WalkFamilies WalkBridge PartitionUnity RetainedUnit LatticePaths SmallFieldDecay
  CompressedInverse SmallFieldBlocks Blocks SequenceIndex BlockFormDirichlet.LayerBump MultiscaleAverages
  SequenceAverages

open scoped Classical

variable {N : ℕ}

namespace WGrid

variable (G : WGrid)

/-- **`h̄²_□` at the image of a bond**: the values agree, or both vanish. -/
lemma hsq_lbMap {U : Config N (SequenceAverages.N0 G.T)} {U' : Config N (SequenceAverages.N0 G.T')}
    {q : Cube G.T G.hM G.hR} (hq : G.CubeOK U U' q) (c : LBond G.T) (hc : initialFine G.T c ∈ G.X) :
    hsq G.hD' (G.cm q) (G.lbMap c hc) = hsq G.hD q c := by
  show hWDir _ G.hM' G.hR' G.hD' (G.cm q) (initialFine G.T' (G.lbMap c hc)) ^ 2 =
    hWDir _ G.hM G.hR G.hD q (initialFine G.T c) ^ 2
  rw [G.initialFine_lbMap]
  by_cases h0 : hWDir _ G.hM G.hR G.hD q (initialFine G.T c) ≠ 0 ∨
      hWDir _ G.hM' G.hR' G.hD' (G.cm q) (G.τ.map (initialFine G.T c)) ≠ 0
  · rw [G.hmapH hq _ hc h0]
  · push Not at h0
    rw [h0.1, h0.2]

/-- **`h̄²_□` vanishes at the bonds of the second setting which are not images.** -/
lemma hsq_nonimage {q : Cube G.T G.hM G.hR} (hg : G.Good q) (c' : LBond G.T')
    (hc' : ¬ ∃ c, ∃ hc : initialFine G.T c ∈ G.X, G.lbMap c hc = c') : hsq G.hD' (G.cm q) c' = 0 := by
  show hWDir _ G.hM' G.hR' G.hD' (G.cm q) (initialFine G.T' c') ^ 2 = 0
  by_contra h0
  have h1 : hWDir _ G.hM' G.hR' G.hD' (G.cm q) (initialFine G.T' c') ≠ 0 := fun h => h0 (by rw [h]; ring)
  have h2 := hWDir_ne_enl G.hD' (G.cm q) h1
  have h3 : enl q 0 ⊆ G.X := fun x hx => hg.2 (enl_mono q (by norm_num) hx)
  obtain ⟨z, hz, he⟩ := G.enl_img hg (by norm_num) h3 h2
  exact hc' (G.lbond_pre c' hz he.symm)

variable [NeZero N]

/-- **`Ĉ` is carried at the bonds in the support of `h̄_□`** of a cube of the level `j ≥ n − 1` with `CubeOK`, for
`h ≥ 2`. -/
lemma chat_near (hL5 : 2 ≤ hS G.T) {U : Config N (SequenceAverages.N0 G.T)}
    {U' : Config N (SequenceAverages.N0 G.T')} {q : Cube G.T G.hM G.hR} (hq : G.CubeOK U U' q)
    (hqn1 : G.n ≤ (q.1 : ℕ) + 1)
    (f : LBond G.T → Matrix (Fin N) (Fin N) ℂ) (c : LBond G.T) (hc : initialFine G.T c ∈ G.X)
    {a : ℤ} (hx : ∀ i, |(initialFine G.T c i - ciSite q i).valMinAbs| ≤ a)
    (ha : a + (((2 * hS G.T + 1) ^ G.n : ℕ) : ℤ) * ((9 * hS G.T + 3 : ℕ) : ℤ) ≤ (G.ρB q.1 : ℤ))
    (ha' : a + ((radL (hS G.T) G.n (8 * hS G.T + 2) : ℕ) : ℤ) ≤ (G.ρB q.1 : ℤ)) :
    WalkFamilies.chat G.S' G.n (Vq (hS G.T') G.T'.mT G.T'.k U' G.n) (G.transportD f) (G.lbMap c hc) =
      WalkFamilies.chat G.S G.n (Vq (hS G.T) G.T.mT G.T.k U G.n) f c := by
  have h3 := (G.room_near hL5 hq.2.2.1 hqn1).2.2.1
  have h4 := (G.room_near hL5 hq.2.2.1 hqn1).2.2.2
  have hR9 : (((9 * hS G.T + 3 : ℕ)) : ℤ) ≤ 8 * (2 * hS G.T + 1) := by push_cast; linarith
  have hR : 8 * hS G.T + 2 + hS G.T + 1 = 9 * hS G.T + 3 := by ring
  refine G.chat_tr f c hc (8 * hS G.T + 2) le_rfl (fun z hz v hv => ?_) (fun v hv => ?_) ?_
    (by have := (G.nn_room hL5 (7 * hS G.T + 2) (by omega)).1; push_cast at this ⊢; linarith)
    (by have := (G.nn_room hL5 (7 * hS G.T + 2) (by omega)).2; push_cast at this ⊢; linarith)
  · rw [hR] at hv
    exact G.lv_box_gen hq hx (9 * hS G.T + 3) ha hz v hv
  · rw [hR] at hv
    exact G.lv_small (9 * hS G.T + 3) hR9 v hv
  · exact G.lv_agree_gen hq hx (8 * hS G.T + 2) ha' h3 h4

/-- **`eq:walk-locality` for the term `h̄²_□Ĉ`** at a cube with `CubeOK` and `□̃⁹ ⊆ X`. -/
theorem hchat_term (hL5 : 2 ≤ hS G.T) {U : Config N (SequenceAverages.N0 G.T)}
    {U' : Config N (SequenceAverages.N0 G.T')} {q : Cube G.T G.hM G.hR} (hq : G.CubeOK U U' q) (hg : G.Good q)
    (f : LBond G.T → Matrix (Fin N) (Fin N) ℂ) :
    hMul (hsq G.hD' (G.cm q)) (WalkFamilies.chat G.S' G.n (Vq (hS G.T') G.T'.mT G.T'.k U' G.n) (G.transportD f)) =
      G.transportD (hMul (hsq G.hD q) (WalkFamilies.chat G.S G.n (Vq (hS G.T) G.T.mT G.T.k U G.n) f)) := by
  funext c'
  show (((hsq G.hD' (G.cm q) c' : ℝ) : ℂ)) •
    WalkFamilies.chat G.S' G.n (Vq (hS G.T') G.T'.mT G.T'.k U' G.n) (G.transportD f) c' = _
  by_cases hex : ∃ c, ∃ hc : initialFine G.T c ∈ G.X, G.lbMap c hc = c'
  · obtain ⟨c, hc, rfl⟩ := hex
    rw [G.transportD_map]
    show _ = (((hsq G.hD q c : ℝ) : ℂ)) • WalkFamilies.chat G.S G.n (Vq (hS G.T) G.T.mT G.T.k U G.n) f c
    rw [G.hsq_lbMap hq c hc]
    by_cases h0 : hWDir _ G.hM G.hR G.hD q (initialFine G.T c) = 0
    · have : hsq G.hD q c = 0 := by show hWDir _ G.hM G.hR G.hD q (initialFine G.T c) ^ 2 = 0; rw [h0]; ring
      rw [this]
      simp
    · have hx := G.enl0_near hq (hWDir_ne_enl G.hD q h0)
      by_cases hqn1 : G.n ≤ (q.1 : ℕ) + 1
      · have hr := G.room_near hL5 hq.2.2.1 hqn1
        have hLn : (0 : ℤ) ≤ (((2 * hS G.T + 1) ^ G.n : ℕ) : ℤ) := by positivity
        have m1 : (((2 * hS G.T + 1) ^ G.n : ℕ) : ℤ) * ((9 * hS G.T + 3 : ℕ) : ℤ) ≤
            (((2 * hS G.T + 1) ^ G.n : ℕ) : ℤ) * ((13 * hS G.T + 4 : ℕ) : ℤ) :=
          mul_le_mul_of_nonneg_left (by push_cast; linarith) hLn
        have m2 : (0 : ℤ) ≤ (((2 * hS G.T + 1) ^ G.n : ℕ) : ℤ) * ((4 * hS G.T + 1 : ℕ) : ℤ) := by positivity
        rw [G.chat_near hL5 hq hqn1 f c hc hx (by linarith [hr.2.1]) (by linarith [hr.1])]
      · -- below the level `n − 1` the bonds near the cube have scales below `n`: `Ĉ` vanishes at both bonds
        have hP0 : (0 : ℤ) ≤ ((G.S.L ^ (G.mw + (q.1 : ℕ)) : ℕ) : ℤ) := by positivity
        have hsc : c.1.1 ≤ (q.1 : ℕ) + 1 := G.lbond_scale_near hq c fun i => (hx i).trans (by linarith)
        have h1 : ¬ RetainedUnit.FromBO G.S G.n c := fun h => by
          have := fromBO_scale (S := G.S) (n := G.n) (c := c) h
          omega
        have h2 : ¬ RetainedUnit.FromBO G.S' G.n (G.lbMap c hc) := fun h => by
          have := fromBO_scale (S := G.S') (n := G.n) (c := G.lbMap c hc) h
          have e : (G.lbMap c hc).1.1 = c.1.1 := rfl
          omega
        have e2 : WalkFamilies.chat G.S' G.n (Vq (hS G.T') G.T'.mT G.T'.k U' G.n) (G.transportD f) (G.lbMap c hc) = 0 :=
          chat_of_not _ _ h2
        have e1 : WalkFamilies.chat G.S G.n (Vq (hS G.T) G.T.mT G.T.k U G.n) f c = 0 := chat_of_not _ _ h1
        rw [e2, e1]
  · rw [G.transportD_nmem _ hex, G.hsq_nonimage hg c' hex]
    simp

end WGrid

end GridMaps
end CoreLean
