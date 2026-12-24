module

public import CoreLean.GridU11
public import CoreLean.GridU14

@[expose] public section

/-! # The unit terms `h̄²_□(ĝ − R_{𝖻(𝒪)})` and `h̄²_□Ĉᵀ` under grid maps

`R_{𝖻(𝒪)}` keeps the data at the bonds carried by `𝖻(𝒪)`, which include the bonds with their first end in `X` and
their images (`restrS_bO_X`, `restrS_bO_X'`). With `ghat_tr` (for which `Ω_{n+2}` corresponds on `X`, `hO2`) the term
`h̄²_□(ĝ − R_{𝖻(𝒪)})` is carried (`hghat_term`). For `h̄²_□Ĉᵀ`, `chatT_tr` needs `Ĉ` carried at the bonds within
`4h + 1` of a bond in the support of `h̄_□`, whose first ends lie within `P + Lⁿ(4h+1)` of the centre, where
`chat_near` applies (`room_near`); so it is carried (`hchatT_term`).
* `WGrid.restrS_bO_X`, `WGrid.restrS_bO_X'`, `WGrid.ghat_near`, `WGrid.hghat_term`, `WGrid.hchatT_term`. -/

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

/-- **`R_{𝖻(𝒪)}` at the image of a bond is `R_{𝖻(𝒪)}` at the bond** on the transported data, when the second end
of the bond of `T^{(n)}` under it has its fine site in `X`. -/
lemma restrS_lbMap (g : LBond G.T → Matrix (Fin N) (Fin N) ℂ) (c : LBond G.T) (hc : initialFine G.T c ∈ G.X)
    (hze : ∀ z : Site (nn (hS G.T) G.T.mT G.T.k G.n), upN (hS G.T) G.T.mT G.T.k G.n z = initialFine G.T c →
      upN (hS G.T) G.T.mT G.T.k G.n (ofs z (Pi.single c.1.2.2 1)) ∈ G.X) :
    restrS G.S' G.n (bO G.S' G.n) (G.transportD g) (G.lbMap c hc) = restrS G.S G.n (bO G.S G.n) g c := by
  classical
  have h := G.fromBO_map_iff c hc hze
  have e1 := @WalkFamilies.restrS_apply N G.S' G.n (bO G.S' G.n) (G.transportD g) (G.lbMap c hc)
  have e2 := @WalkFamilies.restrS_apply N G.S G.n (bO G.S G.n) g c
  refine e1.trans (Eq.trans ?_ e2.symm)
  by_cases hB : RetainedUnit.FromBO G.S G.n c
  · exact (if_pos (h.2 hB)).trans ((G.transportD_map g c hc).trans (if_pos hB).symm)
  · exact (if_neg (fun h' => hB (h.1 h'))).trans (if_neg hB).symm

end WGrid

/-- `R_{𝖻(𝒪)}` vanishes at the bonds of the layers which carry no bond of `𝖻(𝒪)`. -/
lemma restrS_of_not {S : SeqDom} {n : ℕ} (g : LBond (oldSeq S n) → Matrix (Fin N) (Fin N) ℂ)
    {c : LBond (oldSeq S n)} (h : ¬ RetainedUnit.FromBO S n c) : restrS S n (bO S n) g c = 0 := by
  classical
  rw [@WalkFamilies.restrS_apply N S n (bO S n) g c]
  exact if_neg h

/-- `Ĉᵀ` vanishes at the bonds of the layers which carry no bond of `𝖻(𝒪)`. -/
lemma chatT_of_not [NeZero N] {S : SeqDom} {n : ℕ} (hn : n < S.k) (hroom : 4 * hS S + 2 ≤ nn (hS S) S.mT S.k n)
    (V : Config N (nn (hS S) S.mT S.k n)) (μ : LBond (oldSeq S n) → Matrix (Fin N) (Fin N) ℂ)
    {c : LBond (oldSeq S n)} (h : ¬ RetainedUnit.FromBO S n c) : WalkFamilies.chatT S n V μ c = 0 := by
  refine mat_eq_of_ntr fun Z => ?_
  rw [ntr_mul_comm, ntr_mul_comm Z]
  have h0 : ∀ d, WalkFamilies.chat S n V (Pi.single c Z) d = 0 := fun d => by
    by_contra h0
    obtain ⟨h1, -⟩ := WalkFamilies.chat_single_support hn hroom V c d Z h0
    exact h h1
  rw [chatT_entry S n V μ c Z]
  simp [h0, ntr]

namespace WGrid

variable (G : WGrid)

variable [NeZero N]

/-- **`ĝ` is carried at the bonds in the support of `h̄_□`** of a cube with `CubeOK`, for `h ≥ 2`, when `Ω_{n+2}`
corresponds on `X`. -/
lemma ghat_near (hL5 : 2 ≤ hS G.T)
    (hO2 : ∀ x ∈ G.X, (G.S.ef x ∈ G.S.Ω (G.n + 2) ↔ G.S'.ef (G.τ.map x) ∈ G.S'.Ω (G.n + 2)))
    {U : Config N (SequenceAverages.N0 G.T)} {U' : Config N (SequenceAverages.N0 G.T')}
    {q : Cube G.T G.hM G.hR} (hq : G.CubeOK U U' q) (hqn1 : G.n ≤ (q.1 : ℕ) + 1)
    (f : LBond G.T → Matrix (Fin N) (Fin N) ℂ) (c : LBond G.T) (hc : initialFine G.T c ∈ G.X)
    {a : ℤ} (hx : ∀ i, |(initialFine G.T c i - ciSite q i).valMinAbs| ≤ a)
    (ha : a + (((2 * hS G.T + 1) ^ G.n : ℕ) : ℤ) * ((9 * hS G.T + 3 : ℕ) : ℤ) ≤ (G.ρB q.1 : ℤ))
    (ha' : a + ((radL (hS G.T) G.n (8 * hS G.T + 2) : ℕ) : ℤ) ≤ (G.ρB q.1 : ℤ))
    (har : a + (((2 * hS G.T + 1) ^ G.n : ℕ) : ℤ) * ((8 * hS G.T + 3 : ℕ) : ℤ) +
      ((radL (hS G.T) G.n (4 * hS G.T + 1) : ℕ) : ℤ) ≤ (G.ρB q.1 : ℤ)) :
    WalkFamilies.ghat G.S' G.n (Vq (hS G.T') G.T'.mT G.T'.k U' G.n) (G.transportD f) (G.lbMap c hc) =
      WalkFamilies.ghat G.S G.n (Vq (hS G.T) G.T.mT G.T.k U G.n) f c := by
  have h3 := (G.room_near hL5 hq.2.2.1 hqn1).2.2.1
  have h4 := (G.room_near hL5 hq.2.2.1 hqn1).2.2.2
  have hLn : (0 : ℤ) ≤ (((2 * hS G.T + 1) ^ G.n : ℕ) : ℤ) := by positivity
  have ha8 : a + (((2 * hS G.T + 1) ^ G.n : ℕ) : ℤ) * ((8 * hS G.T + 3 : ℕ) : ℤ) ≤ (G.ρB q.1 : ℤ) := by
    have : (((2 * hS G.T + 1) ^ G.n : ℕ) : ℤ) * ((8 * hS G.T + 3 : ℕ) : ℤ) ≤
        (((2 * hS G.T + 1) ^ G.n : ℕ) : ℤ) * ((9 * hS G.T + 3 : ℕ) : ℤ) :=
      mul_le_mul_of_nonneg_left (by push_cast; linarith) hLn
    linarith
  have hbox := fun z (hz : upN (hS G.T) G.T.mT G.T.k G.n z = initialFine G.T c) =>
    G.lv_box_gen hq hx (8 * hS G.T + 3) ha8 hz
  refine G.ghat_tr f c hc (8 * hS G.T + 2) le_rfl
    (fun z hz v hv => hbox z hz v fun i => (hv i).trans (by push_cast; omega))
    (fun v hv => G.lv_small (8 * hS G.T + 3) (by push_cast; linarith) v fun i => (hv i).trans (by push_cast; omega))
    (fun z hz v hv => hO2 _ (hbox z hz v fun i => (hv i).trans (by push_cast; omega)))
    (G.lv_agree_gen hq hx (8 * hS G.T + 2) ha' h3 h4)
    (G.nn_room hL5 (8 * hS G.T + 2) le_rfl).1 (G.nn_room hL5 (8 * hS G.T + 2) le_rfl).2
    ((G.lv_good_gen hq hx (8 * hS G.T + 3) har).imp id fun hg z hz v hv =>
      hg z hz v fun i => (hv i).trans (by push_cast; omega))

/-- **`eq:walk-locality` for the term `h̄²_□(ĝ − R_{𝖻(𝒪)})`** of `lem:unit-form-walks` at a cube with `CubeOK` and
`□̃⁹ ⊆ X`, when `Ω_{n+2}` corresponds on `X`. -/
theorem hghat_term (hL5 : 2 ≤ hS G.T)
    (hO2 : ∀ x ∈ G.X, (G.S.ef x ∈ G.S.Ω (G.n + 2) ↔ G.S'.ef (G.τ.map x) ∈ G.S'.Ω (G.n + 2)))
    {U : Config N (SequenceAverages.N0 G.T)} {U' : Config N (SequenceAverages.N0 G.T')}
    {q : Cube G.T G.hM G.hR} (hq : G.CubeOK U U' q) (hg : G.Good q) (f : LBond G.T → Matrix (Fin N) (Fin N) ℂ) :
    hMul (hsq G.hD' (G.cm q)) (((WalkFamilies.ghat G.S' G.n (Vq (hS G.T') G.T'.mT G.T'.k U' G.n) -
        restrS G.S' G.n (bO G.S' G.n) : (LBond (oldSeq G.S' G.n) → Matrix (Fin N) (Fin N) ℂ) →L[ℂ]
          (LBond (oldSeq G.S' G.n) → Matrix (Fin N) (Fin N) ℂ))) (G.transportD f)) =
      G.transportD (hMul (hsq G.hD q) (((WalkFamilies.ghat G.S G.n (Vq (hS G.T) G.T.mT G.T.k U G.n) -
        restrS G.S G.n (bO G.S G.n) : (LBond (oldSeq G.S G.n) → Matrix (Fin N) (Fin N) ℂ) →L[ℂ]
          (LBond (oldSeq G.S G.n) → Matrix (Fin N) (Fin N) ℂ))) f)) := by
  funext c'
  show (((hsq G.hD' (G.cm q) c' : ℝ) : ℂ)) • (WalkFamilies.ghat G.S' G.n (Vq (hS G.T') G.T'.mT G.T'.k U' G.n)
    (G.transportD f) c' - restrS G.S' G.n (bO G.S' G.n) (G.transportD f) c') = _
  by_cases hex : ∃ c, ∃ hc : initialFine G.T c ∈ G.X, G.lbMap c hc = c'
  · obtain ⟨c, hc, rfl⟩ := hex
    rw [G.transportD_map]
    show _ = (((hsq G.hD q c : ℝ) : ℂ)) • (WalkFamilies.ghat G.S G.n (Vq (hS G.T) G.T.mT G.T.k U G.n) f c -
      restrS G.S G.n (bO G.S G.n) f c)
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
        have hze : ∀ z : Site (nn (hS G.T) G.T.mT G.T.k G.n),
            upN (hS G.T) G.T.mT G.T.k G.n z = initialFine G.T c →
            upN (hS G.T) G.T.mT G.T.k G.n (ofs z (Pi.single c.1.2.2 1)) ∈ G.X := fun z hz =>
          G.lv_box hq hqn1 hx 1 (by push_cast; linarith) hz _
            fun i => abs_single_le_one c.1.2.2 i (c := 1) (by simp)
        rw [G.restrS_lbMap f c hc hze, G.ghat_near hL5 hO2 hq hqn1 f c hc hx (by linarith [hr.2.1])
          (by linarith [hr.1]) (G.room_read hL5 hq.2.2.1 hqn1)]
      · -- below the level `n − 1` the bonds near the cube carry no bond of `𝖻(𝒪)`
        have hP0 : (0 : ℤ) ≤ ((G.S.L ^ (G.mw + (q.1 : ℕ)) : ℕ) : ℤ) := by positivity
        have hsc : c.1.1 ≤ (q.1 : ℕ) + 1 := G.lbond_scale_near hq c fun i => (hx i).trans (by linarith)
        have h1 : ¬ RetainedUnit.FromBO G.S G.n c := fun h => by
          have := fromBO_scale (S := G.S) (n := G.n) (c := c) h
          omega
        have h2 : ¬ RetainedUnit.FromBO G.S' G.n (G.lbMap c hc) := fun h => by
          have := fromBO_scale (S := G.S') (n := G.n) (c := G.lbMap c hc) h
          have e : (G.lbMap c hc).1.1 = c.1.1 := rfl
          omega
        have e1 : WalkFamilies.ghat G.S' G.n (Vq (hS G.T') G.T'.mT G.T'.k U' G.n) (G.transportD f) (G.lbMap c hc) = 0 :=
          ghat_of_not _ _ h2
        have e2 : WalkFamilies.ghat G.S G.n (Vq (hS G.T) G.T.mT G.T.k U G.n) f c = 0 := ghat_of_not _ _ h1
        have e3 : restrS G.S' G.n (bO G.S' G.n) (G.transportD f) (G.lbMap c hc) = 0 := restrS_of_not _ h2
        have e4 : restrS G.S G.n (bO G.S G.n) f c = 0 := restrS_of_not _ h1
        rw [e1, e2, e3, e4]
  · rw [G.transportD_nmem _ hex, G.hsq_nonimage hg c' hex]
    simp

/-- **`eq:walk-locality` for the term `h̄²_□Ĉᵀ`** of `lem:unit-form-walks` at a cube with `CubeOK` and `□̃⁹ ⊆ X`. -/
theorem hchatT_term (hL5 : 2 ≤ hS G.T) {U : Config N (SequenceAverages.N0 G.T)}
    {U' : Config N (SequenceAverages.N0 G.T')} {q : Cube G.T G.hM G.hR} (hq : G.CubeOK U U' q) (hg : G.Good q)
    (f : LBond G.T → Matrix (Fin N) (Fin N) ℂ) :
    hMul (hsq G.hD' (G.cm q)) (WalkFamilies.chatT G.S' G.n (Vq (hS G.T') G.T'.mT G.T'.k U' G.n) (G.transportD f)) =
      G.transportD (hMul (hsq G.hD q) (WalkFamilies.chatT G.S G.n (Vq (hS G.T) G.T.mT G.T.k U G.n) f)) := by
  funext c'
  show (((hsq G.hD' (G.cm q) c' : ℝ) : ℂ)) •
    WalkFamilies.chatT G.S' G.n (Vq (hS G.T') G.T'.mT G.T'.k U' G.n) (G.transportD f) c' = _
  by_cases hex : ∃ c, ∃ hc : initialFine G.T c ∈ G.X, G.lbMap c hc = c'
  · obtain ⟨c, hc, rfl⟩ := hex
    rw [G.transportD_map]
    show _ = (((hsq G.hD q c : ℝ) : ℂ)) • WalkFamilies.chatT G.S G.n (Vq (hS G.T) G.T.mT G.T.k U G.n) f c
    rw [G.hsq_lbMap hq c hc]
    by_cases h0 : hWDir _ G.hM G.hR G.hD q (initialFine G.T c) = 0
    · have : hsq G.hD q c = 0 := by show hWDir _ G.hM G.hR G.hD q (initialFine G.T c) ^ 2 = 0; rw [h0]; ring
      rw [this]
      simp
    · have hx := G.enl0_near hq (hWDir_ne_enl G.hD q h0)
      have hroom1 : 4 * hS G.T + 2 ≤ nn (hS G.T) G.T.mT G.T.k G.n := by
        have := (G.nn_room hL5 (4 * hS G.T + 2) (by omega)).1
        have : ((4 * hS G.T + 2 : ℕ) : ℤ) ≤ (nn (hS G.T) G.T.mT G.T.k G.n : ℤ) := by push_cast at this ⊢; linarith
        exact_mod_cast this
      have hroom2 : 4 * hS G.T' + 2 ≤ nn (hS G.T') G.T'.mT G.T'.k G.n := by
        have := (G.nn_room hL5 (4 * hS G.T + 2) (by omega)).2
        have hhh : hS G.T' = hS G.T := G.hS_eq
        have h2 : ((4 * hS G.T + 2 : ℕ) : ℤ) ≤ (nn (hS G.T') G.T'.mT G.T'.k G.n : ℤ) := by
          push_cast at this ⊢; linarith
        calc 4 * hS G.T' + 2 = 4 * hS G.T + 2 := by rw [hhh]
          _ ≤ nn (hS G.T') G.T'.mT G.T'.k G.n := by exact_mod_cast h2
      by_cases hqn1 : G.n ≤ (q.1 : ℕ) + 1
      · have hr := G.room_near hL5 hq.2.2.1 hqn1
        have hqn := hq.2.2.1
        have hLn : (0 : ℤ) ≤ (((2 * hS G.T + 1) ^ G.n : ℕ) : ℤ) := by positivity
        have hP0 : (0 : ℤ) ≤ ((G.S.L ^ (G.mw + (q.1 : ℕ)) : ℕ) : ℤ) := by positivity
        have hPn : G.S.L ^ (G.mw + (q.1 : ℕ)) ≤ G.S.L ^ (G.mw + G.n) := Nat.pow_le_pow_right G.S.Lpos (by omega)
        have hNz : (40 : ℤ) * ((G.S.L ^ (G.mw + (q.1 : ℕ)) : ℕ) : ℤ) < (SequenceAverages.N0 G.T : ℤ) := by
          have := G.hsm40
          have h : 40 * G.S.L ^ (G.mw + (q.1 : ℕ)) < SequenceAverages.N0 G.T := by
            show 40 * G.S.L ^ (G.mw + (q.1 : ℕ)) < SequenceAverages.N0 (walkSeq G.S G.n G.mw G.hmw G.hC); omega
          exact_mod_cast h
        -- `Lⁿ(4h + 1) ≤ P_q`
        have hk := G.lv_rad_le hqn1
        have h41 : (((2 * hS G.T + 1) ^ G.n : ℕ) : ℤ) * ((4 * hS G.T + 1 : ℕ) : ℤ) ≤
            ((G.S.L ^ (G.mw + (q.1 : ℕ)) : ℕ) : ℤ) := by
          have m : (((2 * hS G.T + 1) ^ G.n : ℕ) : ℤ) * (2 * ((4 * hS G.T + 1 : ℕ) : ℤ)) ≤
              (((2 * hS G.T + 1) ^ G.n : ℕ) : ℤ) * (8 * (2 * hS G.T + 1)) :=
            mul_le_mul_of_nonneg_left (by push_cast; linarith) hLn
          have e : (((2 * hS G.T + 1) ^ G.n : ℕ) : ℤ) * (2 * ((4 * hS G.T + 1 : ℕ) : ℤ)) =
              2 * ((((2 * hS G.T + 1) ^ G.n : ℕ) : ℤ) * ((4 * hS G.T + 1 : ℕ) : ℤ)) := by ring
          linarith
        have m9 : (((2 * hS G.T + 1) ^ G.n : ℕ) : ℤ) * ((4 * hS G.T + 1 : ℕ) : ℤ) +
            (((2 * hS G.T + 1) ^ G.n : ℕ) : ℤ) * ((9 * hS G.T + 3 : ℕ) : ℤ) =
            (((2 * hS G.T + 1) ^ G.n : ℕ) : ℤ) * ((13 * hS G.T + 4 : ℕ) : ℤ) := by push_cast; ring
        have hr42 : ((4 * hS G.T + 2 : ℕ) : ℤ) ≤ 8 * (2 * hS G.T + 1) := by push_cast; linarith
        refine congrArg _ (G.chatT_tr f c hc hroom1 hroom2
          (fun z hz v hv => G.lv_box hq hqn1 hx (4 * hS G.T + 2) hr42 hz v hv)
          (fun v hv => G.lv_small (4 * hS G.T + 2) hr42 v hv) fun c'' hc'' z w hz hw hnr Z => ?_)
        obtain ⟨v, hv, rfl⟩ := hnr
        -- the first end of `c''` lies within `P_q + Lⁿ(4h+1)` of the centre
        have hwe : initialFine G.T c'' =
            ofs (initialFine G.T c) (fun σ => (((2 * hS G.T + 1) ^ G.n : ℕ) : ℤ) * v σ) := by
          rw [← hw, upN_ofs _ _ _ _ G.n_le_kT, hz]
        have hx'' : ∀ i, |(initialFine G.T c'' i - ciSite q i).valMinAbs| ≤
            ((G.S.L ^ (G.mw + (q.1 : ℕ)) : ℕ) : ℤ) +
              (((2 * hS G.T + 1) ^ G.n : ℕ) : ℤ) * ((4 * hS G.T + 1 : ℕ) : ℤ) := by
          rw [hwe]
          refine G.near_ofs q hx (fun i => ?_) (by linarith)
          rw [abs_mul, abs_of_nonneg hLn]
          exact mul_le_mul_of_nonneg_left (hv i) hLn
        exact G.chat_near hL5 hq hqn1 (Pi.single c Z) c'' hc'' hx'' (by linarith [hr.2.1]) (by linarith [hr.1])
      · -- below the level `n − 1` the bonds near the cube carry no bond of `𝖻(𝒪)`
        have hP0 : (0 : ℤ) ≤ ((G.S.L ^ (G.mw + (q.1 : ℕ)) : ℕ) : ℤ) := by positivity
        have hsc : c.1.1 ≤ (q.1 : ℕ) + 1 := G.lbond_scale_near hq c fun i => (hx i).trans (by linarith)
        have h1 : ¬ RetainedUnit.FromBO G.S G.n c := fun h => by
          have := fromBO_scale (S := G.S) (n := G.n) (c := c) h
          omega
        have h2 : ¬ RetainedUnit.FromBO G.S' G.n (G.lbMap c hc) := fun h => by
          have := fromBO_scale (S := G.S') (n := G.n) (c := G.lbMap c hc) h
          have e : (G.lbMap c hc).1.1 = c.1.1 := rfl
          omega
        have e1 : WalkFamilies.chatT G.S' G.n (Vq (hS G.T') G.T'.mT G.T'.k U' G.n) (G.transportD f)
            (G.lbMap c hc) = 0 := chatT_of_not G.hn' hroom2 _ _ h2
        have e2 : WalkFamilies.chatT G.S G.n (Vq (hS G.T) G.T.mT G.T.k U G.n) f c = 0 := chatT_of_not G.hn hroom1 _ _ h1
        rw [e1, e2]
  · rw [G.transportD_nmem _ hex, G.hsq_nonimage hg c' hex]
    simp

end WGrid

end GridMaps
end CoreLean
