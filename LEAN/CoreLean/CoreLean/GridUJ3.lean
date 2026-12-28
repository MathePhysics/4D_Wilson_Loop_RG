module

public import CoreLean.US8a
public import CoreLean.GridU11
public import CoreLean.GridU12
public import CoreLean.GridU13
public import CoreLean.GridUnitsV
public import CoreLean.GridUJ2

@[expose] public section

/-! # The current `𝒥_w = liftF ∘ 𝒥(w) ∘ R_{𝖻(𝒪)}` under grid maps

The current with a datum `w` is the operator `jop = liftF ∘ curOpW(w) ∘ R_{𝖻(𝒪)}`, where `curOpW(w)` is the operator of
the bilinear form `curW(w)(B, B') = -2⟨Emb hL C̃^{(2)}(B, B'), w⟩` for the pairing `pF` of the forms of the level `n`.
Its value at a bond `b` is read off from `curW(w)(δ_bZ, ·)` (`curOpW_ext`, `curOpW_zero`). For data `w` on the bonds
with their initial site in `□̃⁰` of a cube with `CubeOK`, the pairing is a sum over these bonds and their images
(`pairLB_transport_supp`), at which `Emb hL C̃^{(2)}` agrees (`embB_lbOf`, `hmapV_Ct2_tr`) on the forms of the data
and on the forms concentrated on corresponding bonds (`deltaB_tr`); at a bond of the second setting which is not an
image, the concentrated form vanishes on the boxes of the image bonds (`deltaB_far`), so `C̃^{(2)}` there is
`C̃^{(2)}(0, ·) = 0` (`Ct2bil_zero_left`, `hmapV_zero`) and the value is `0` (`curW_far`). So the current commutes with
the transports (`jop_tr`).
* `pairLB_comm`, `Ct2bil_zero_left`, `hmapV_zero`, `embB_lbOf`, `curOpW_ext`, `curOpW_zero`,
  `WGrid.pairLB_transport_supp`, `WGrid.deltaB_tr`, `WGrid.deltaB_far`, `WGrid.supp_geom`, `WGrid.curW_tr`,
  `WGrid.curW_far`, `WGrid.jop_tr`. -/

open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean
namespace GridMaps

open Lattices WalkLocal WalkBridge PartitionUnity RetainedUnit LatticePaths SmallFieldDecay CompressedInverse
  SmallFieldBlocks Blocks SequenceIndex BlockFormDirichlet.LayerBump MultiscaleAverages SequenceAverages RelativeAverage

open scoped Classical

variable {N : ℕ}

/-- `C̃^{(2)}(0, ·) = 0`. -/
lemma Ct2bil_zero_left {n : ℕ} [NeZero n] (V : Config N n) (b : Form1 N n) (y : Site n) (μ : Fin 4) (h : ℕ) :
    Ct2bil V 0 b y μ h = 0 := by
  unfold Ct2bil
  rw [map_zero, ContinuousLinearMap.zero_apply, smul_zero]

variable [NeZero N]

/-- `hL 0 = 0`. -/
lemma hmapV_zero (S : SeqDom) (n : ℕ) (V : Config N (nn (hS S) S.mT S.k n)) :
    hmapV S n V (fun _ => 0) = 0 := by
  unfold hmapV
  simp only [map_zero, Finset.sum_const_zero]

/-- **`Emb` at the bond carried by a bond of `𝖻(𝒪)`.** -/
lemma embB_lbOf (S : SeqDom) {n : ℕ} (hn : n < S.k) (B : Form1 N (nn (hS S) S.mT S.k n))
    {b : Fin 4 × Site (nn (hS S) S.mT S.k n)} (hb : b ∈ bO S n) :
    embB S n B (WalkFamilies.lbOf hn b hb) = (((WalkFamilies.lbOf hn b hb).ac : ℝ) : ℂ)⁻¹ • B b.1 b.2 := by
  rw [embB_of_fromBO S n B _ (WalkFamilies.fromBO_lbOf hn hb),
    WalkFamilies.fromBO_choose_eq (WalkFamilies.fromBO_lbOf hn hb) rfl]

/-- **The value of `curOpW(w)B'` at a bond is read off from `curW(w)(δ_bZ, B')`.** -/
lemma curOpW_ext {S S' : SeqDom} {n : ℕ} {V : Config N (nn (hS S) S.mT S.k n)}
    {V' : Config N (nn (hS S') S'.mT S'.k n)} {w : LBond (oldSeq S n) → Matrix (Fin N) (Fin N) ℂ}
    {w' : LBond (oldSeq S' n) → Matrix (Fin N) (Fin N) ℂ} {X : Form1 N (nn (hS S) S.mT S.k n)}
    {X' : Form1 N (nn (hS S') S'.mT S'.k n)} (b : Fin 4 × Site (nn (hS S) S.mT S.k n))
    (b' : Fin 4 × Site (nn (hS S') S'.mT S'.k n))
    (h : ∀ Z, WalkFamilies.curW S' n V' w' (deltaB b' Z) X' = WalkFamilies.curW S n V w (deltaB b Z) X) :
    WalkFamilies.curOpW S' n V' w' X' b'.1 b'.2 = WalkFamilies.curOpW S n V w X b.1 b.2 :=
  mat_eq_of_ntr fun Z => by
    have h1 := WalkFamilies.curOpW_spec S' n V' w' (deltaB b' Z) X'
    have h2 := WalkFamilies.curOpW_spec S n V w (deltaB b Z) X
    have e1 : WalkFamilies.pF S' n (deltaB b' Z) (WalkFamilies.curOpW S' n V' w' X') =
        ntr (Z * WalkFamilies.curOpW S' n V' w' X' b'.1 b'.2) := pairForm1_deltaB b' Z _
    have e2 : WalkFamilies.pF S n (deltaB b Z) (WalkFamilies.curOpW S n V w X) =
        ntr (Z * WalkFamilies.curOpW S n V w X b.1 b.2) := pairForm1_deltaB b Z _
    rw [← e1, ← e2, h1, h2, h Z]

/-- **`curOpW(w)B'` vanishes at a bond** where `curW(w)(δ_bZ, B')` vanishes for every `Z`. -/
lemma curOpW_zero {S : SeqDom} {n : ℕ} {V : Config N (nn (hS S) S.mT S.k n)}
    {w : LBond (oldSeq S n) → Matrix (Fin N) (Fin N) ℂ} {X : Form1 N (nn (hS S) S.mT S.k n)}
    (b : Fin 4 × Site (nn (hS S) S.mT S.k n)) (h : ∀ Z, WalkFamilies.curW S n V w (deltaB b Z) X = 0) :
    WalkFamilies.curOpW S n V w X b.1 b.2 = 0 :=
  mat_eq_of_ntr fun Z => by
    have h1 := WalkFamilies.curOpW_spec S n V w (deltaB b Z) X
    have e1 : WalkFamilies.pF S n (deltaB b Z) (WalkFamilies.curOpW S n V w X) =
        ntr (Z * WalkFamilies.curOpW S n V w X b.1 b.2) := pairForm1_deltaB b Z _
    rw [← e1, h1, h Z]
    simp [ntr]

/-- `Emb 0 = 0`. -/
lemma embB_zero (S : SeqDom) (n : ℕ) : embB S n (0 : Form1 N (nn (hS S) S.mT S.k n)) = 0 := by
  funext c
  unfold embB
  split_ifs <;> simp

/-- `Emb` vanishes at the bonds of the layers which carry no bond of `𝖻(𝒪)`. -/
lemma embB_of_not (S : SeqDom) (n : ℕ) (B : Form1 N (nn (hS S) S.mT S.k n)) {c : LBond (oldSeq S n)}
    (h : ¬ RetainedUnit.FromBO S n c) : embB S n B c = 0 := by
  unfold embB
  exact dif_neg h

/-- **The current form vanishes for data on bonds which carry no bond of `𝖻(𝒪)`.** -/
lemma curW_zero_of_supp {S : SeqDom} {n : ℕ} (V : Config N (nn (hS S) S.mT S.k n))
    (w : LBond (oldSeq S n) → Matrix (Fin N) (Fin N) ℂ) (hw : ∀ c, w c ≠ 0 → ¬ RetainedUnit.FromBO S n c)
    (B B' : Form1 N (nn (hS S) S.mT S.k n)) : WalkFamilies.curW S n V w B B' = 0 := by
  unfold WalkFamilies.curW
  have h0 : pairLB (oldSeq S n) N (embB S n (hmapV S n V fun c => Ct2bil V B B'
      (RetainedUnit.cm (hS S) S.mT S.k n c) c.1 (hS S))) w = 0 := by
    rw [WalkFamilies.pairLB_apply']
    refine Finset.sum_eq_zero fun c _ => ?_
    by_cases hc : w c = 0
    · simp [hc, ntr]
    · simp [embB_of_not S n _ (hw c hc), ntr]
  rw [h0]
  simp

/-- **The current vanishes for data on bonds which carry no bond of `𝖻(𝒪)`.** -/
lemma jop_zero_of_supp {S : SeqDom} {n : ℕ} (V : Config N (nn (hS S) S.mT S.k n))
    (w : LBond (oldSeq S n) → Matrix (Fin N) (Fin N) ℂ) (hw : ∀ c, w c ≠ 0 → ¬ RetainedUnit.FromBO S n c)
    (f : LBond (oldSeq S n) → Matrix (Fin N) (Fin N) ℂ) : WalkFamilies.jop S n V w f = 0 := by
  funext c
  show WalkFamilies.liftFL S n (WalkFamilies.curOpW S n V w (WalkFamilies.formOfDataL S n (bO S n) f)) c = 0
  by_cases hfb : RetainedUnit.FromBO S n c
  · rw [WalkFamilies.liftFL_of hfb]
    exact curOpW_zero hfb.choose fun Z => curW_zero_of_supp V w hw _ _
  · exact WalkFamilies.liftFL_of_not hfb _

namespace WGrid

variable (G : WGrid)

/-- The transport of the zero data is zero. -/
lemma transportD_zero : G.transportD (0 : LBond G.T → Matrix (Fin N) (Fin N) ℂ) = 0 := by
  funext c'
  by_cases hex : ∃ c, ∃ hc : initialFine G.T c ∈ G.X, G.lbMap c hc = c'
  · obtain ⟨c, hc, rfl⟩ := hex
    rw [G.transportD_map]
    rfl
  · exact G.transportD_nmem _ hex

/-- **The pairing of transported data on the support**: for data `ν` on the bonds with their initial site within
`2L^{m_w+n}` of the centre of a cube with `CubeOK`, and data `g`, `g'` which agree at the bonds of the support of `ν`
and their images, `(τ_*ν, g')_w = (ν, g)_w`. -/
lemma pairLB_transport_supp {U : Config N (SequenceAverages.N0 G.T)}
    {U' : Config N (SequenceAverages.N0 G.T')} {q : WalkFamilies.Cube G.T G.hM G.hR} (hq : G.CubeOK U U' q)
    (ν g : LBond G.T → Matrix (Fin N) (Fin N) ℂ) (g' : LBond G.T' → Matrix (Fin N) (Fin N) ℂ)
    (hν : ∀ c, ν c ≠ 0 → (∀ i, |(initialFine G.T c i - ciSite q i).valMinAbs| ≤
      2 * ((G.S.L ^ (G.mw + (q.1 : ℕ)) : ℕ) : ℤ)))
    (hg : ∀ c (hc : initialFine G.T c ∈ G.X), ν c ≠ 0 → g' (G.lbMap c hc) = g c) :
    SequenceIndex.pairLB G.T' N (G.transportD ν) g' = SequenceIndex.pairLB G.T N ν g := by
  have hsub := fun {z : Site (SequenceAverages.N0 G.T)}
    (hz : ∀ i, |(z i - ciSite q i).valMinAbs| ≤ 2 * ((G.S.L ^ (G.mw + (q.1 : ℕ)) : ℕ) : ℤ)) =>
    G.near2_X hq (z := z) fun i => (hz i).trans (by
      have : (0 : ℤ) ≤ ((G.S.L ^ (G.mw + (q.1 : ℕ)) : ℕ) : ℤ) := by positivity
      omega)
  rw [WalkFamilies.pairLB_apply', WalkFamilies.pairLB_apply']
  symm
  refine Finset.sum_bij_ne_zero (fun c _ hne => G.lbMap c (hsub (hν c fun h0 => hne (by rw [h0]; simp [ntr]))))
    (fun _ _ _ => Finset.mem_univ _) (fun c₁ _ _ c₂ _ _ h => G.lbMap_inj _ _ h) (fun c' _ hne => ?_)
    (fun c _ hne => ?_)
  · have hν' : G.transportD ν c' ≠ 0 := fun h0 => hne (by rw [h0]; simp [ntr])
    have hex : ∃ c, ∃ hc : initialFine G.T c ∈ G.X, G.lbMap c hc = c' := by
      by_contra hn
      exact hν' (G.transportD_nmem ν hn)
    obtain ⟨c, hc, rfl⟩ := hex
    rw [G.transportD_map] at hν'
    refine ⟨c, Finset.mem_univ _, fun h0 => hne ?_, rfl⟩
    rw [G.ac_lbMap, G.transportD_map, hg c hc hν']
    exact h0
  · have hν0 : ν c ≠ 0 := fun h0 => hne (by rw [h0]; simp [ntr])
    rw [G.ac_lbMap, G.transportD_map, hg c _ hν0]

/-- **The forms concentrated on corresponding bonds agree on corresponding boxes** whose sites lie in `X`. -/
lemma deltaB_tr {z z'' : Site (nn (hS G.T) G.T.mT G.T.k G.n)} (hz : upN (hS G.T) G.T.mT G.T.k G.n z ∈ G.X)
    (hz'' : upN (hS G.T) G.T.mT G.T.k G.n z'' ∈ G.X) (R : ℕ)
    (hX : ∀ v : Fin 4 → ℤ, (∀ i, |v i| ≤ (R : ℤ)) → upN (hS G.T) G.T.mT G.T.k G.n (ofs z'' v) ∈ G.X)
    (hsm : ∀ v : Fin 4 → ℤ, (∀ i, |v i| ≤ (R : ℤ)) →
      (∀ i, 2 * |(((2 * hS G.T + 1) ^ G.n : ℕ) : ℤ) * v i| < (SequenceAverages.N0 G.T : ℤ)) ∧
      (∀ i, 2 * |(((2 * hS G.T + 1) ^ G.n : ℕ) : ℤ) * v i| < (SequenceAverages.N0 G.T' : ℤ)))
    (μ : Fin 4) (Z : Matrix (Fin N) (Fin N) ℂ) :
    ∀ v : Fin 4 → ℤ, (∀ i, |v i| ≤ (R : ℤ)) → ∀ ν,
      deltaB (G.τ.σ μ, G.τn z) Z (G.τ.σ ν) (ofs (G.τn z'') (v ∘ G.τ.σ.symm)) = deltaB (μ, z) Z ν (ofs z'' v) := by
  intro v hv ν
  have hw := hX v hv
  rw [← G.τn_ofs v hz'' hw (hsm v hv).1 (hsm v hv).2, deltaB_apply, deltaB_apply]
  have e : (G.τn (ofs z'' v) = G.τn z) ↔ (ofs z'' v = z) :=
    ⟨fun h => G.τn_inj hw hz h, fun h => by rw [h]⟩
  simp only [e, EmbeddingLike.apply_eq_iff_eq]

/-- **A form concentrated on a bond of the second setting whose site is not an image vanishes on the boxes of the
images.** -/
lemma deltaB_far {z'' : Site (nn (hS G.T) G.T.mT G.T.k G.n)} (hz'' : upN (hS G.T) G.T.mT G.T.k G.n z'' ∈ G.X)
    {z' : Site (nn (hS G.T') G.T'.mT G.T'.k G.n)}
    (hz' : ¬ ∃ z, upN (hS G.T) G.T.mT G.T.k G.n z ∈ G.X ∧ G.τn z = z') (R : ℕ)
    (hX : ∀ v : Fin 4 → ℤ, (∀ i, |v i| ≤ (R : ℤ)) → upN (hS G.T) G.T.mT G.T.k G.n (ofs z'' v) ∈ G.X)
    (hsm : ∀ v : Fin 4 → ℤ, (∀ i, |v i| ≤ (R : ℤ)) →
      (∀ i, 2 * |(((2 * hS G.T + 1) ^ G.n : ℕ) : ℤ) * v i| < (SequenceAverages.N0 G.T : ℤ)) ∧
      (∀ i, 2 * |(((2 * hS G.T + 1) ^ G.n : ℕ) : ℤ) * v i| < (SequenceAverages.N0 G.T' : ℤ)))
    (μ : Fin 4) (Z : Matrix (Fin N) (Fin N) ℂ) :
    ∀ v : Fin 4 → ℤ, (∀ i, |v i| ≤ (R : ℤ)) → ∀ ν,
      deltaB (μ, z') Z (G.τ.σ ν) (ofs (G.τn z'') (v ∘ G.τ.σ.symm)) = (0 : Form1 N (nn (hS G.T) G.T.mT G.T.k G.n)) ν (ofs z'' v) := by
  intro v hv ν
  have hw := hX v hv
  rw [← G.τn_ofs v hz'' hw (hsm v hv).1 (hsm v hv).2, deltaB_apply, if_neg]
  · rfl
  · rintro ⟨-, h⟩
    exact hz' ⟨_, hw, h⟩

/-- **The geometry at a bond of `□̃⁰`** of a cube with `CubeOK`, for `h ≥ 2`: the boxes of the radius `9h + 2` around
the site `z` of the bond (at the level `n`) have their fine sites in `X` and are small compared with the tori, the
configurations agree on the fine box of the radius `radL_n(8h + 2)`, and `2(7h + 2)` is below the sides. -/
lemma supp_geom (hL5 : 2 ≤ hS G.T) {U : Config N (SequenceAverages.N0 G.T)}
    {U' : Config N (SequenceAverages.N0 G.T')} {q : WalkFamilies.Cube G.T G.hM G.hR} (hq : G.CubeOK U U' q) (hqn1 : G.n ≤ (q.1 : ℕ) + 1)
    {z : Site (nn (hS G.T) G.T.mT G.T.k G.n)} (h0 : upN (hS G.T) G.T.mT G.T.k G.n z ∈ WalkFamilies.enl q 0) :
    (∀ v : Fin 4 → ℤ, (∀ i, |v i| ≤ ((8 * hS G.T + 2 + hS G.T + 1 : ℕ) : ℤ)) →
      upN (hS G.T) G.T.mT G.T.k G.n (ofs z v) ∈ G.X) ∧
    (∀ v : Fin 4 → ℤ, (∀ i, |v i| ≤ ((8 * hS G.T + 2 + hS G.T + 1 : ℕ) : ℤ)) →
      (∀ i, 2 * |(((2 * hS G.T + 1) ^ G.n : ℕ) : ℤ) * v i| < (SequenceAverages.N0 G.T : ℤ)) ∧
      (∀ i, 2 * |(((2 * hS G.T + 1) ^ G.n : ℕ) : ℤ) * v i| < (SequenceAverages.N0 G.T' : ℤ))) ∧
    AgreeP G.τ.σ U U' (upN (hS G.T) G.T.mT G.T.k G.n z) (G.τ.map (upN (hS G.T) G.T.mT G.T.k G.n z))
      (radL (hS G.T) G.n (8 * hS G.T + 2)) ∧
    2 * ((7 * hS G.T + 2 : ℕ) : ℤ) < (nn (hS G.T) G.T.mT G.T.k G.n : ℤ) ∧
    2 * ((7 * hS G.T + 2 : ℕ) : ℤ) < (nn (hS G.T') G.T'.mT G.T'.k G.n : ℤ) := by
  have hx := G.enl0_near hq h0
  have hr := G.room_near hL5 hq.2.2.1 hqn1
  have hR : 8 * hS G.T + 2 + hS G.T + 1 = 9 * hS G.T + 3 := by ring
  have hR9 : (((9 * hS G.T + 3 : ℕ)) : ℤ) ≤ 8 * (2 * hS G.T + 1) := by push_cast; linarith
  have hLn : (0 : ℤ) ≤ (((2 * hS G.T + 1) ^ G.n : ℕ) : ℤ) := by positivity
  have m1 : (((2 * hS G.T + 1) ^ G.n : ℕ) : ℤ) * ((9 * hS G.T + 3 : ℕ) : ℤ) ≤
      (((2 * hS G.T + 1) ^ G.n : ℕ) : ℤ) * ((13 * hS G.T + 4 : ℕ) : ℤ) :=
    mul_le_mul_of_nonneg_left (by push_cast; linarith) hLn
  have m2 : (0 : ℤ) ≤ (((2 * hS G.T + 1) ^ G.n : ℕ) : ℤ) * ((4 * hS G.T + 1 : ℕ) : ℤ) := by positivity
  refine ⟨fun v hv => ?_, fun v hv => ?_, ?_, (G.nn_room hL5 (7 * hS G.T + 2) (by omega)).1,
    (G.nn_room hL5 (7 * hS G.T + 2) (by omega)).2⟩
  · rw [hR] at hv
    exact G.lv_box_gen hq hx (9 * hS G.T + 3) (by linarith [hr.2.1]) rfl v hv
  · rw [hR] at hv
    exact G.lv_small (9 * hS G.T + 3) hR9 v hv
  · exact G.lv_agree_gen hq hx (8 * hS G.T + 2) (by linarith [hr.1]) hr.2.2.1 hr.2.2.2

/-- **`Emb` at the image of a bond**: at a bond `c` carried by `(ν, z)` with `upN z ∈ X`, `Emb B'` at `τc` is `Emb B`
at `c` when `B'(ν, τₙz) = B(ν, z)`. -/
lemma embB_tr_at (c : LBond G.T) (hc : initialFine G.T c ∈ G.X) {z : Site (nn (hS G.T) G.T.mT G.T.k G.n)}
    (hzX : upN (hS G.T) G.T.mT G.T.k G.n z ∈ G.X)
    (hb : (c.1.2.2, z) ∈ bO G.S G.n) (hb' : (G.τ.σ c.1.2.2, G.τn z) ∈ bO G.S' G.n)
    (hcz : WalkFamilies.lbOf G.hn (c.1.2.2, z) hb = c)
    (B : Form1 N (nn (hS G.S) G.S.mT G.S.k G.n)) (B' : Form1 N (nn (hS G.S') G.S'.mT G.S'.k G.n))
    (hB : B' (G.τ.σ c.1.2.2) (G.τn z) = B c.1.2.2 z) :
    embB G.S' G.n B' (G.lbMap c hc) = embB G.S G.n B c := by
  have hmap : G.lbMap c hc = WalkFamilies.lbOf G.hn' (G.τ.σ c.1.2.2, G.τn z) (hb') := by
    have := G.lbMap_lbOf hzX c.1.2.2 hb hb' (G.initialFine_lbOf_mem hzX c.1.2.2 hb)
    rw [← this]
    congr 1
    exact hcz.symm
  have hac : ((WalkFamilies.lbOf G.hn' (G.τ.σ c.1.2.2, G.τn z) (hb')).ac : ℝ) =
      (WalkFamilies.lbOf G.hn (c.1.2.2, z) (hb)).ac := by
    show sp G.S'.L G.S'.k G.n = sp G.S.L G.S.k G.n
    rw [G.hL, G.hk]
  calc embB G.S' G.n B' (G.lbMap c hc)
      = embB G.S' G.n B' (WalkFamilies.lbOf G.hn' (G.τ.σ c.1.2.2, G.τn z) (hb')) := congrArg _ hmap
    _ = (((WalkFamilies.lbOf G.hn' (G.τ.σ c.1.2.2, G.τn z) (hb')).ac : ℝ) : ℂ)⁻¹ •
          B' (G.τ.σ c.1.2.2) (G.τn z) := embB_lbOf G.S' G.hn' B' (hb')
    _ = (((WalkFamilies.lbOf G.hn (c.1.2.2, z) (hb)).ac : ℝ) : ℂ)⁻¹ • B c.1.2.2 z := by
          rw [hac, hB]
    _ = embB G.S G.n B (WalkFamilies.lbOf G.hn (c.1.2.2, z) (hb)) :=
          (embB_lbOf G.S G.hn B (hb)).symm
    _ = embB G.S G.n B c := congrArg _ hcz

/-- **The current form at corresponding bonds**: for data `w` on the bonds with their initial site in `□̃⁰` of a cube
with `CubeOK`, `curW(τ_*w)(δ_{(μ,τₙz)}Z, R_{𝖻(𝒪')}τ_*f) = curW(w)(δ_{(μ,z)}Z, R_{𝖻(𝒪)}f)`. -/
theorem curW_tr (hL5 : 2 ≤ hS G.T) {U : Config N (SequenceAverages.N0 G.T)}
    {U' : Config N (SequenceAverages.N0 G.T')} {q : WalkFamilies.Cube G.T G.hM G.hR} (hq : G.CubeOK U U' q) (hqn1 : G.n ≤ (q.1 : ℕ) + 1)
    (w : LBond G.T → Matrix (Fin N) (Fin N) ℂ) (hw : ∀ c, w c ≠ 0 → initialFine G.T c ∈ WalkFamilies.enl q 0)
    (f : LBond G.T → Matrix (Fin N) (Fin N) ℂ) {z : Site (nn (hS G.T) G.T.mT G.T.k G.n)}
    (hz : upN (hS G.T) G.T.mT G.T.k G.n z ∈ G.X) (μ : Fin 4) (Z : Matrix (Fin N) (Fin N) ℂ) :
    WalkFamilies.curW G.S' G.n (Vq (hS G.T') G.T'.mT G.T'.k U' G.n) (G.transportD w) (deltaB (G.τ.σ μ, G.τn z) Z)
        (WalkFamilies.formOfDataL G.S' G.n (bO G.S' G.n) (G.transportD f)) =
      WalkFamilies.curW G.S G.n (Vq (hS G.T) G.T.mT G.T.k U G.n) w (deltaB (μ, z) Z)
        (WalkFamilies.formOfDataL G.S G.n (bO G.S G.n) f) := by
  have hP0 : (0 : ℤ) ≤ ((G.S.L ^ (G.mw + (q.1 : ℕ)) : ℕ) : ℤ) := by positivity
  unfold WalkFamilies.curW
  congr 2
  refine (CoreLean.GridMaps.pairLB_comm _ _ _).trans ((G.pairLB_transport_supp hq w _ _ (fun c hc0 i => ?_)
    (fun c hc hc0 => ?_)).trans (CoreLean.GridMaps.pairLB_comm _ _ _))
  · have := G.enl0_near hq (hw c hc0) i
    linarith
  · -- the bond `c` near the cube carries a bond of `𝖻(𝒪)` exactly when its image does
    have hc0X : initialFine G.T c ∈ WalkFamilies.enl q 0 := hw c hc0
    have hxc := G.enl0_near hq hc0X
    have hze : ∀ z : Site (nn (hS G.T) G.T.mT G.T.k G.n), upN (hS G.T) G.T.mT G.T.k G.n z = initialFine G.T c →
        upN (hS G.T) G.T.mT G.T.k G.n (ofs z (Pi.single c.1.2.2 1)) ∈ G.X := fun z hz =>
      G.lv_box hq hqn1 hxc 1 (by push_cast; linarith) hz _
        fun i => abs_single_le_one c.1.2.2 i (c := 1) (by simp)
    have hcmap := G.fromBO_map_iff c hc hze
    by_cases hcB : RetainedUnit.FromBO G.S G.n c
    swap
    · exact (embB_of_not G.S' G.n _ (fun h => hcB (hcmap.1 h))).trans (embB_of_not G.S G.n _ hcB).symm
    have hsc := fromBO_scale (S := G.S) (n := G.n) (c := c) hcB
    obtain ⟨z'', hz'', hcz1, hcz1'⟩ := G.lbond_lbOf c hc hsc
    have hz''X : upN (hS G.T) G.T.mT G.T.k G.n z'' ∈ G.X := by rw [hz'']; exact hc
    have hb : (c.1.2.2, z'') ∈ bO G.S G.n :=
      (fromBO_iff (S := G.S) (n := G.n) (c := c) (b := (c.1.2.2, z'')) hcz1).1 hcB
    have hb' : (G.τ.σ c.1.2.2, G.τn z'') ∈ bO G.S' G.n :=
      (fromBO_iff (S := G.S') (n := G.n) (c := G.lbMap c hc) (b := (G.τ.σ c.1.2.2, G.τn z'')) hcz1').1 (hcmap.2 hcB)
    have hcz : WalkFamilies.lbOf G.hn (c.1.2.2, z'') hb = c := Subtype.ext hcz1
    obtain ⟨hX9, hsm9, hA, hnn, hnn'⟩ := G.supp_geom hL5 hq hqn1 (z := z'') (by rw [hz'']; exact hc0X)
    have hR' : ∀ v : Fin 4 → ℤ, (∀ i, |v i| ≤ ((8 * hS G.T + 2 : ℕ) : ℤ)) →
        ∀ i, |v i| ≤ ((8 * hS G.T + 2 + hS G.T + 1 : ℕ) : ℤ) := fun v hv i => by
      have := hv i; push_cast at this ⊢; omega
    have hR1 : ∀ v : Fin 4 → ℤ, (∀ i, |v i| ≤ ((8 * hS G.T + 2 + 1 : ℕ) : ℤ)) →
        ∀ i, |v i| ≤ ((8 * hS G.T + 2 + hS G.T + 1 : ℕ) : ℤ) := fun v hv i => by
      have := hv i; push_cast at this ⊢; omega
    have hH := G.hmapV_Ct2_tr z'' (8 * hS G.T + 2) le_rfl
      (fun v hv => hX9 v fun i => (hv i).trans (by push_cast; omega)) hA hnn hnn' (deltaB (μ, z) Z)
      (WalkFamilies.formOfDataL G.S G.n (bO G.S G.n) f) (deltaB (G.τ.σ μ, G.τn z) Z)
      (WalkFamilies.formOfDataL G.S' G.n (bO G.S' G.n) (G.transportD f))
      (G.deltaB_tr hz hz''X (8 * hS G.T + 2) (fun v hv => hX9 v (hR' v hv)) (fun v hv => hsm9 v (hR' v hv)) μ Z)
      (G.formOfData_corr f (8 * hS G.T + 2) (fun v hv => hX9 v (hR1 v hv)) (fun v hv => hsm9 v (hR1 v hv)))
      c.1.2.2
    exact G.embB_tr_at c hc hz''X hb hb' hcz _ _ hH

/-- **The current form vanishes at the bonds of the second setting which are not images**, for data on the bonds with
their initial site in `□̃⁰` of a cube with `CubeOK`. -/
theorem curW_far (hL5 : 2 ≤ hS G.T) {U : Config N (SequenceAverages.N0 G.T)}
    {U' : Config N (SequenceAverages.N0 G.T')} {q : WalkFamilies.Cube G.T G.hM G.hR} (hq : G.CubeOK U U' q) (hqn1 : G.n ≤ (q.1 : ℕ) + 1)
    (w : LBond G.T → Matrix (Fin N) (Fin N) ℂ) (hw : ∀ c, w c ≠ 0 → initialFine G.T c ∈ WalkFamilies.enl q 0)
    (f : LBond G.T → Matrix (Fin N) (Fin N) ℂ) {z' : Site (nn (hS G.T') G.T'.mT G.T'.k G.n)}
    (hz' : ¬ ∃ z, upN (hS G.T) G.T.mT G.T.k G.n z ∈ G.X ∧ G.τn z = z') (μ : Fin 4) (Z : Matrix (Fin N) (Fin N) ℂ) :
    WalkFamilies.curW G.S' G.n (Vq (hS G.T') G.T'.mT G.T'.k U' G.n) (G.transportD w) (deltaB (μ, z') Z)
        (WalkFamilies.formOfDataL G.S' G.n (bO G.S' G.n) (G.transportD f)) = 0 := by
  have hP0 : (0 : ℤ) ≤ ((G.S.L ^ (G.mw + (q.1 : ℕ)) : ℕ) : ℤ) := by positivity
  have h0 : SequenceIndex.pairLB G.T N w (0 : LBond G.T → Matrix (Fin N) (Fin N) ℂ) = 0 := by
    rw [WalkFamilies.pairLB_apply']
    simp [ntr]
  have key : ∀ P' : LBond (oldSeq G.S' G.n) → Matrix (Fin N) (Fin N) ℂ,
      (∀ c (hc : initialFine G.T c ∈ G.X), w c ≠ 0 → P' (G.lbMap c hc) = 0) →
      SequenceIndex.pairLB (oldSeq G.S' G.n) N P' (G.transportD w) = 0 := fun P' hP' =>
    (CoreLean.GridMaps.pairLB_comm _ _ _).trans ((G.pairLB_transport_supp hq w 0 P' (fun c hc0 i => by
      have := G.enl0_near hq (hw c hc0) i
      linarith) hP').trans h0)
  unfold WalkFamilies.curW
  refine (congrArg (fun t => -(2 * t)) (key _ fun c hc hc0 => ?_)).trans (by simp)
  · -- the image bond carries a bond of `𝖻(𝒪')` only if `c` carries one of `𝖻(𝒪)`
    have hc0X : initialFine G.T c ∈ WalkFamilies.enl q 0 := hw c hc0
    have hxc := G.enl0_near hq hc0X
    have hze : ∀ z : Site (nn (hS G.T) G.T.mT G.T.k G.n), upN (hS G.T) G.T.mT G.T.k G.n z = initialFine G.T c →
        upN (hS G.T) G.T.mT G.T.k G.n (ofs z (Pi.single c.1.2.2 1)) ∈ G.X := fun z hz =>
      G.lv_box hq hqn1 hxc 1 (by push_cast; linarith) hz _
        fun i => abs_single_le_one c.1.2.2 i (c := 1) (by simp)
    have hcmap := G.fromBO_map_iff c hc hze
    by_cases hcB : RetainedUnit.FromBO G.S G.n c
    swap
    · exact embB_of_not G.S' G.n _ (fun h => hcB (hcmap.1 h))
    have hsc := fromBO_scale (S := G.S) (n := G.n) (c := c) hcB
    obtain ⟨z'', hz'', hcz1, hcz1'⟩ := G.lbond_lbOf c hc hsc
    have hz''X : upN (hS G.T) G.T.mT G.T.k G.n z'' ∈ G.X := by rw [hz'']; exact hc
    have hb : (c.1.2.2, z'') ∈ bO G.S G.n :=
      (fromBO_iff (S := G.S) (n := G.n) (c := c) (b := (c.1.2.2, z'')) hcz1).1 hcB
    have hb' : (G.τ.σ c.1.2.2, G.τn z'') ∈ bO G.S' G.n :=
      (fromBO_iff (S := G.S') (n := G.n) (c := G.lbMap c hc) (b := (G.τ.σ c.1.2.2, G.τn z'')) hcz1').1 (hcmap.2 hcB)
    have hcz : WalkFamilies.lbOf G.hn (c.1.2.2, z'') hb = c := Subtype.ext hcz1
    obtain ⟨hX9, hsm9, hA, hnn, hnn'⟩ := G.supp_geom hL5 hq hqn1 (z := z'') (by rw [hz'']; exact hc0X)
    have hR' : ∀ v : Fin 4 → ℤ, (∀ i, |v i| ≤ ((8 * hS G.T + 2 : ℕ) : ℤ)) →
        ∀ i, |v i| ≤ ((8 * hS G.T + 2 + hS G.T + 1 : ℕ) : ℤ) := fun v hv i => by
      have := hv i; push_cast at this ⊢; omega
    have hR1 : ∀ v : Fin 4 → ℤ, (∀ i, |v i| ≤ ((8 * hS G.T + 2 + 1 : ℕ) : ℤ)) →
        ∀ i, |v i| ≤ ((8 * hS G.T + 2 + hS G.T + 1 : ℕ) : ℤ) := fun v hv i => by
      have := hv i; push_cast at this ⊢; omega
    have hH := G.hmapV_Ct2_tr z'' (8 * hS G.T + 2) le_rfl
      (fun v hv => hX9 v fun i => (hv i).trans (by push_cast; omega)) hA hnn hnn' 0
      (WalkFamilies.formOfDataL G.S G.n (bO G.S G.n) f) (deltaB (μ, z') Z)
      (WalkFamilies.formOfDataL G.S' G.n (bO G.S' G.n) (G.transportD f))
      (G.deltaB_far hz''X hz' (8 * hS G.T + 2) (fun v hv => hX9 v (hR' v hv)) (fun v hv => hsm9 v (hR' v hv)) μ Z)
      (G.formOfData_corr f (8 * hS G.T + 2) (fun v hv => hX9 v (hR1 v hv)) (fun v hv => hsm9 v (hR1 v hv)))
      c.1.2.2
    have hz0 : (fun c => Ct2bil (Vq (hS G.T) G.T.mT G.T.k U G.n) 0 (WalkFamilies.formOfDataL G.S G.n (bO G.S G.n) f)
        (RetainedUnit.cm (hS G.S) G.S.mT G.S.k G.n c) c.1 (hS G.S)) = fun _ => 0 :=
      funext fun c => Ct2bil_zero_left _ _ _ _ _
    have h2 : hmapV G.S G.n (Vq (hS G.T) G.T.mT G.T.k U G.n) (fun c => Ct2bil (Vq (hS G.T) G.T.mT G.T.k U G.n) 0
        (WalkFamilies.formOfDataL G.S G.n (bO G.S G.n) f) (RetainedUnit.cm (hS G.S) G.S.mT G.S.k G.n c) c.1
        (hS G.S)) c.1.2.2 z'' = 0 :=
      (congrFun (congrFun (congrArg (hmapV G.S G.n (Vq (hS G.T) G.T.mT G.T.k U G.n)) hz0) c.1.2.2) z'').trans
        (congrFun (congrFun (hmapV_zero G.S G.n _) c.1.2.2) z'')
    exact (G.embB_tr_at c hc hz''X hb hb' hcz 0 _ (hH.trans h2)).trans (congrFun (embB_zero G.S G.n) c)

/-- **The current `liftF ∘ curOpW(w) ∘ R_{𝖻(𝒪)}` commutes with the transports**, for data `w` on the bonds with their
initial site in `□̃⁰` of a cube with `CubeOK`, `h ≥ 2`, when the bonds with their first end in `X` carry a bond of
`𝖻(𝒪)` exactly when their images carry one of `𝖻(𝒪')` (`hbO`). -/
theorem jop_tr (hL5 : 2 ≤ hS G.T) {U : Config N (SequenceAverages.N0 G.T)}
    {U' : Config N (SequenceAverages.N0 G.T')} {q : WalkFamilies.Cube G.T G.hM G.hR} (hq : G.CubeOK U U' q)
    (hbO : ∀ (c : LBond G.T) (hc : initialFine G.T c ∈ G.X),
      RetainedUnit.FromBO G.S' G.n (G.lbMap c hc) ↔ RetainedUnit.FromBO G.S G.n c)
    (w : LBond G.T → Matrix (Fin N) (Fin N) ℂ) (hw : ∀ c, w c ≠ 0 → initialFine G.T c ∈ WalkFamilies.enl q 0)
    (f : LBond G.T → Matrix (Fin N) (Fin N) ℂ) :
    WalkFamilies.jop G.S' G.n (Vq (hS G.T') G.T'.mT G.T'.k U' G.n) (G.transportD w) (G.transportD f) =
      G.transportD (WalkFamilies.jop G.S G.n (Vq (hS G.T) G.T.mT G.T.k U G.n) w f) := by
  by_cases hqn1 : G.n ≤ (q.1 : ℕ) + 1
  swap
  · -- below the level `n − 1` the data lie on bonds of scales below `n`: both currents vanish
    have hP0 : (0 : ℤ) ≤ ((G.S.L ^ (G.mw + (q.1 : ℕ)) : ℕ) : ℤ) := by positivity
    have hsw : ∀ c, w c ≠ 0 → c.1.1 ≤ (q.1 : ℕ) + 1 := fun c hc =>
      G.lbond_scale_near hq c fun i => (G.enl0_near hq (hw c hc) i).trans (by linarith)
    have h1 : ∀ c, w c ≠ 0 → ¬ RetainedUnit.FromBO G.S G.n c := fun c hc h => by
      have := fromBO_scale (S := G.S) (n := G.n) (c := c) h
      have := hsw c hc
      omega
    have h2 : ∀ c', G.transportD w c' ≠ 0 → ¬ RetainedUnit.FromBO G.S' G.n c' := fun c' hc' h => by
      by_cases hex : ∃ c, ∃ hc : initialFine G.T c ∈ G.X, G.lbMap c hc = c'
      · obtain ⟨c, hc, rfl⟩ := hex
        rw [G.transportD_map] at hc'
        have := fromBO_scale (S := G.S') (n := G.n) (c := G.lbMap c hc) h
        have e : (G.lbMap c hc).1.1 = c.1.1 := rfl
        have := hsw c hc'
        omega
      · exact hc' (G.transportD_nmem _ hex)
    have e1 : WalkFamilies.jop G.S' G.n (Vq (hS G.T') G.T'.mT G.T'.k U' G.n) (G.transportD w) (G.transportD f) = 0 :=
      jop_zero_of_supp (S := G.S') (n := G.n) _ (G.transportD w) h2 _
    have e2 : WalkFamilies.jop G.S G.n (Vq (hS G.T) G.T.mT G.T.k U G.n) w f = 0 :=
      jop_zero_of_supp (S := G.S) (n := G.n) _ w h1 _
    rw [e1, e2]
    exact G.transportD_zero.symm
  funext c'
  by_cases hex : ∃ c, ∃ hc : initialFine G.T c ∈ G.X, G.lbMap c hc = c'
  · obtain ⟨c, hc, rfl⟩ := hex
    refine Eq.trans ?_ (G.transportD_map _ c hc).symm
    by_cases hcB : RetainedUnit.FromBO G.S G.n c
    swap
    · -- neither bond carries a bond of `𝖻(𝒪)`
      have hcB' : ¬ RetainedUnit.FromBO G.S' G.n (G.lbMap c hc) := fun h => hcB ((hbO c hc).1 h)
      exact (WalkFamilies.liftFL_of_not hcB' _).trans (WalkFamilies.liftFL_of_not hcB _).symm
    have hsc := fromBO_scale (S := G.S) (n := G.n) (c := c) hcB
    obtain ⟨z, hz, hcz1, hcz1'⟩ := G.lbond_lbOf c hc hsc
    have hzX : upN (hS G.T) G.T.mT G.T.k G.n z ∈ G.X := by rw [hz]; exact hc
    have hb : (c.1.2.2, z) ∈ bO G.S G.n :=
      (fromBO_iff (S := G.S) (n := G.n) (c := c) (b := (c.1.2.2, z)) hcz1).1 hcB
    have hb' : (G.τ.σ c.1.2.2, G.τn z) ∈ bO G.S' G.n :=
      (fromBO_iff (S := G.S') (n := G.n) (c := G.lbMap c hc) (b := (G.τ.σ c.1.2.2, G.τn z)) hcz1').1 ((hbO c hc).2 hcB)
    have hcz : WalkFamilies.lbOf G.hn (c.1.2.2, z) hb = c := Subtype.ext hcz1
    have hmap : G.lbMap c hc = WalkFamilies.lbOf G.hn' (G.τ.σ c.1.2.2, G.τn z) hb' := Subtype.ext hcz1'.symm
    calc WalkFamilies.jop G.S' G.n (Vq (hS G.T') G.T'.mT G.T'.k U' G.n) (G.transportD w) (G.transportD f)
          (G.lbMap c hc)
        = WalkFamilies.jop G.S' G.n (Vq (hS G.T') G.T'.mT G.T'.k U' G.n) (G.transportD w) (G.transportD f)
          (WalkFamilies.lbOf G.hn' (G.τ.σ c.1.2.2, G.τn z) hb') := congrArg _ hmap
      _ = WalkFamilies.curOpW G.S' G.n (Vq (hS G.T') G.T'.mT G.T'.k U' G.n) (G.transportD w)
          (WalkFamilies.formOfDataL G.S' G.n (bO G.S' G.n) (G.transportD f)) (G.τ.σ c.1.2.2) (G.τn z) :=
          WalkFamilies.liftFL_lbOf G.hn' hb' _
      _ = WalkFamilies.curOpW G.S G.n (Vq (hS G.T) G.T.mT G.T.k U G.n) w
          (WalkFamilies.formOfDataL G.S G.n (bO G.S G.n) f) c.1.2.2 z :=
          curOpW_ext (S := G.S) (S' := G.S') (n := G.n) (V := Vq (hS G.T) G.T.mT G.T.k U G.n)
            (V' := Vq (hS G.T') G.T'.mT G.T'.k U' G.n) (w := w) (w' := G.transportD w)
            (X := WalkFamilies.formOfDataL G.S G.n (bO G.S G.n) f)
            (X' := WalkFamilies.formOfDataL G.S' G.n (bO G.S' G.n) (G.transportD f)) (c.1.2.2, z) (G.τ.σ c.1.2.2, G.τn z)
            fun Z => G.curW_tr hL5 hq hqn1 w hw f hzX c.1.2.2 Z
      _ = WalkFamilies.jop G.S G.n (Vq (hS G.T) G.T.mT G.T.k U G.n) w f
          (WalkFamilies.lbOf G.hn (c.1.2.2, z) hb) :=
          (WalkFamilies.liftFL_lbOf G.hn hb _).symm
      _ = WalkFamilies.jop G.S G.n (Vq (hS G.T) G.T.mT G.T.k U G.n) w f c := congrArg _ hcz
  · refine Eq.trans ?_ (G.transportD_nmem _ hex).symm
    show WalkFamilies.liftFL G.S' G.n (WalkFamilies.curOpW G.S' G.n (Vq (hS G.T') G.T'.mT G.T'.k U' G.n)
      (G.transportD w) (WalkFamilies.formOfDataL G.S' G.n (bO G.S' G.n) (G.transportD f))) c' = 0
    by_cases hfb : RetainedUnit.FromBO G.S' G.n c'
    · rw [WalkFamilies.liftFL_of hfb]
      refine curOpW_zero (S := G.S') (n := G.n) (V := Vq (hS G.T') G.T'.mT G.T'.k U' G.n) (w := G.transportD w)
        (X := WalkFamilies.formOfDataL G.S' G.n (bO G.S' G.n) (G.transportD f)) hfb.choose fun Z => ?_
      -- the site of `c'` is not the image of a site of `X`: else `c'` would be the image of a bond
      have hz' : ¬ ∃ z, upN (hS G.T) G.T.mT G.T.k G.n z ∈ G.X ∧ G.τn z = hfb.choose.2 := by
        rintro ⟨z, hzX, hτ⟩
        apply hex
        have e1 := fromBO_lbOf_eq G.S' G.hn' hfb
        have he0 : initialFine G.T' c' = upN (hS G.T') G.T'.mT G.T'.k G.n hfb.choose.2 :=
          (congrArg (initialFine G.T') e1).symm.trans (initialFine_lbOf G.S' G.hn' hfb.choose hfb.choose_spec.1)
        have he : initialFine G.T' c' = G.τ.map (upN (hS G.T) G.T.mT G.T.k G.n z) := by
          rw [he0, ← hτ]
          exact G.upN_τn hzX
        exact ⟨G.mkBond c' hzX he, by have := G.initialFine_mkBond c' hzX he; rw [this]; exact hzX,
          G.lbMap_mkBond c' hzX he⟩
      exact G.curW_far hL5 hq hqn1 w hw f hz' hfb.choose.1 Z
    · simp only [WalkFamilies.liftFL, LinearMap.pi_apply, dif_neg hfb, LinearMap.zero_apply]

end WGrid

end GridMaps
end CoreLean
