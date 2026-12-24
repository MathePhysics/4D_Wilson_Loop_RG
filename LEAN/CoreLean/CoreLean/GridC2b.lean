module

public import CoreLean.GridVWTerms
public import CoreLean.GridC2a

@[expose] public section

/-! # `B^{(j)}(c)` and `𝖢^{(2)}` at the image bonds under grid maps

At a bond of the layers whose initial site lies within `2L^{m_w+n}` of the centre of a cube with `CubeOK`, the map
`A ↦ B^{(j)}(c)` of the second sequence at the image bond is that of the first sequence on agreeing `1`-forms
(`remMap_near`, from `Bseq_agree₂`), and it depends on the form on the fine box of the radius `radL_n 0` only
(`remMap_self`). The maps of the two sequences are each other's composites with the local pull-backs between the boxes
around the initial site and its image, whose round trips are idempotent, so their second derivatives at `0`
correspond (`fderiv2_of_comp_idem`), and `𝖢^{(2)}` at the image bond is `𝖢^{(2)}` at the bond on agreeing forms
(`C2_near`). Along a permutation `σ` of the directions the two maps correspond where `RemBox` holds, in particular near `0`
under the goodness of the averages in `CubeOK` (`levGood_init`), and the map is analytic at `0`; so the second derivatives
correspond (`fderiv2_of_eventually_comp`).
* `remMap_bond`, `locPull_congr`, `WGrid.remMap_near`, `WGrid.remMap_self`, `WGrid.tF_box`, `WGrid.C2_near`. -/

open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean
namespace GridMaps

open Lattices WalkLocal WalkFamilies WalkBridge PartitionUnity RetainedUnit LatticePaths SmallFieldDecay
  CompressedInverse SmallFieldBlocks Blocks SequenceIndex BlockFormDirichlet.LayerBump MultiscaleAverages

variable {N : ℕ}

/-- `A ↦ B^{(j)}(c)` at a bond of the layers: the form `B^{(j)}` at the level of the bond, at the site of its initial
point. -/
lemma remMap_bond (S : SeqDom) (inN : (Matrix (Fin N) (Fin N) ℂ)ˣ → Prop)
    (log : (Matrix (Fin N) (Fin N) ℂ)ˣ → Matrix (Fin N) (Fin N) ℂ) (U : Config N (SequenceAverages.N0 S))
    (c : LBond S) (A : Form1 N (SequenceAverages.N0 S)) :
    PairConcrete.remMap S inN log U c A =
      PairConcrete.Bseq (SequenceAverages.hS S) S.mT S.k inN log U (PairConcrete.aC S • A) c.1.1 c.1.2.2
        (SequenceAverages.crd S c.1.1 (S.ef (initialFine S c))) := by
  rw [ef_initialFine]
  rfl

/-- **The pull-back of a form agreeing with another on the box is the restriction of the other.** -/
lemma locPull_congr {n n' : ℕ} [NeZero n] (y : Site n) (y' : Site n') (R : ℕ)
    {B : Fin 4 → Site n → Matrix (Fin N) (Fin N) ℂ} {B' : Fin 4 → Site n' → Matrix (Fin N) (Fin N) ℂ}
    (h : ∀ v : Fin 4 → ℤ, (∀ i, |v i| ≤ (R : ℤ)) → ∀ ν, B' ν (ofs y' v) = B ν (ofs y v)) :
    locPull y y' R B' = locPull y y R B := by
  classical
  funext ν z
  show (if ∀ i, |(z i - y i).valMinAbs| ≤ (R : ℤ) then B' ν (ofs y' fun i => (z i - y i).valMinAbs) else 0) =
    (if ∀ i, |(z i - y i).valMinAbs| ≤ (R : ℤ) then B ν (ofs y fun i => (z i - y i).valMinAbs) else 0)
  split_ifs with hz
  · exact h _ hz ν
  · rfl

open Classical in
/-- **The local pull-back of `1`-forms along `σ`** from the box of the radius `R` around `y'` to that around `y`, `0` elsewhere. -/
def locPullP (σ : Equiv.Perm (Fin 4)) {n n' : ℕ} [NeZero n] (y : Site n) (y' : Site n') (R : ℕ) :
    Form1 N n' →ₗ[ℂ] Form1 N n where
  toFun B' ν z := if ∀ i, |(z i - y i).valMinAbs| ≤ (R : ℤ) then
    B' (σ ν) (ofs y' ((fun i => (z i - y i).valMinAbs) ∘ σ.symm)) else 0
  map_add' B B' := by
    funext ν z
    simp only [Pi.add_apply]
    split_ifs <;> simp
  map_smul' c B := by
    funext ν z
    simp only [Pi.smul_apply, RingHom.id_apply]
    split_ifs <;> simp

lemma locPullP_ofs (σ : Equiv.Perm (Fin 4)) {n n' : ℕ} [NeZero n] (y : Site n) (y' : Site n') (R : ℕ)
    (hRn : 2 * (R : ℤ) < (n : ℤ)) (B' : Form1 N n') (v : Fin 4 → ℤ) (hv : ∀ i, |v i| ≤ (R : ℤ)) (ν : Fin 4) :
    locPullP σ y y' R B' ν (ofs y v) = B' (σ ν) (ofs y' (v ∘ σ.symm)) := by
  classical
  have hv' : ∀ j, 2 * |v j| < (n : ℤ) := fun j => by have := hv j; omega
  show (if ∀ i, |(ofs y v i - y i).valMinAbs| ≤ (R : ℤ) then
    B' (σ ν) (ofs y' ((fun i => (ofs y v i - y i).valMinAbs) ∘ σ.symm)) else 0) = _
  simp only [vma_ofs_sub y v hv', hv, implies_true, ↓reduceIte]

/-- **The pull-back along `σ` of a form agreeing with another along `σ` on the box is the restriction of the other.** -/
lemma locPullP_congr (σ : Equiv.Perm (Fin 4)) {n n' : ℕ} [NeZero n] (y : Site n) (y' : Site n') (R : ℕ)
    {B : Form1 N n} {B' : Form1 N n'}
    (h : ∀ v : Fin 4 → ℤ, (∀ i, |v i| ≤ (R : ℤ)) → ∀ ν, B' (σ ν) (ofs y' (v ∘ σ.symm)) = B ν (ofs y v)) :
    locPullP σ y y' R B' = locPull y y R B := by
  classical
  funext ν z
  show (if ∀ i, |(z i - y i).valMinAbs| ≤ (R : ℤ) then
      B' (σ ν) (ofs y' ((fun i => (z i - y i).valMinAbs) ∘ σ.symm)) else 0) =
    (if ∀ i, |(z i - y i).valMinAbs| ≤ (R : ℤ) then B ν (ofs y fun i => (z i - y i).valMinAbs) else 0)
  split_ifs with hz
  · exact h _ hz ν
  · rfl

namespace WGrid

variable (G : WGrid)

/-- **The goodness of the averages on the fine box around the initial site of a bond** near a cube with `CubeOK`, for `σ ≠ 1`. -/
lemma levGood_init [NeZero N] {U : Config N (SequenceAverages.N0 G.T)} {U' : Config N (SequenceAverages.N0 G.T')}
    {q : Cube G.T G.hM G.hR} (hq : G.CubeOK U U' q) (c : LBond G.T) (hcB : G.NearB q c) :
    G.τ.σ = 1 ∨ ∀ v : Fin 4 → ℤ, (∀ i, |v i| ≤ (radL (SequenceAverages.hS G.T) c.1.1 0 : ℤ)) →
      LevGood (SequenceAverages.hS G.T) G.T.mT G.T.k U
        (ofs (upN (SequenceAverages.hS G.T) G.T.mT G.T.k c.1.1
          (SequenceAverages.crd G.T c.1.1 (G.T.ef (initialFine G.T c)))) v) c.1.1 := by
  have h9 := G.hρB9 _ hq.2.2.1
  have hL1 : (1 : ℤ) ≤ ((G.S.L ^ (G.mw + (q.1 : ℕ)) : ℕ) : ℤ) := by exact_mod_cast Nat.one_le_pow _ _ G.S.Lpos
  have hradz : ((radL (SequenceAverages.hS G.T) c.1.1 0 : ℕ) : ℤ) ≤ ((G.S.L ^ (G.mw + (q.1 : ℕ)) : ℕ) : ℤ) := by
    exact_mod_cast G.radL_le_Pq1 hcB.1
  have hbox := G.box_gen hq hcB.2 (r := ((radL (SequenceAverages.hS G.T) c.1.1 0 : ℕ) : ℤ)) (by omega)
  have e1 : upN (SequenceAverages.hS G.T) G.T.mT G.T.k c.1.1
      (SequenceAverages.crd G.T c.1.1 (G.T.ef (initialFine G.T c))) = initialFine G.T c :=
    upN_crd G.T c.1.1 c.property.1 _ (G.lbond_inLat c)
  rw [e1]
  exact or_iff_not_imp_left.2 fun hσ v hv => G.box_good hq hcB.2
    (ρ := ((G.S.L ^ (G.mw + (q.1 : ℕ)) : ℕ) : ℤ)) (Int.natCast_nonneg _)
    (by have := G.hρB9 _ hq.2.2.1; omega) hσ
    (fun l hl => G.radL_read_le (hl.trans_le hcB.1)) hv
    (lbond_box_scale G.S G.hn G.mw G.hmw G.hC G.hMw (by have := G.hmw4; omega) c hv)

/-- **`A ↦ B^{(j)}(c)` at the image of a bond near a cube with `CubeOK`** is the map at the bond, on forms which agree
on the fine boxes of the radius `radL_j 0`, `j` the scale of the bond, around the initial site and its image. -/
theorem remMap_near [NeZero N] {U : Config N (SequenceAverages.N0 G.T)} {U' : Config N (SequenceAverages.N0 G.T')}
    {q : Cube G.T G.hM G.hR} (hq : G.CubeOK U U' q) (c : LBond G.T) (hc : initialFine G.T c ∈ G.X)
    (hcB : G.NearB q c)
    (A : Form1 N (SequenceAverages.N0 G.T)) (A' : Form1 N (SequenceAverages.N0 G.T'))
    (hA : ∀ v : Fin 4 → ℤ, (∀ i, |v i| ≤ (radL (SequenceAverages.hS G.T) c.1.1 0 : ℤ)) → ∀ μ,
      A' (G.τ.σ μ) (ofs (G.τ.map (initialFine G.T c)) (v ∘ G.τ.σ.symm)) = A μ (ofs (initialFine G.T c) v))
    (hrem : G.τ.σ = 1 ∨ RemBox (SequenceAverages.hS G.T) G.T.mT G.T.k U (PairConcrete.aC G.T • A) c.1.1
      (SequenceAverages.crd G.T c.1.1 (G.T.ef (initialFine G.T c))) 0) :
    PairConcrete.remMap G.T' (fun _ => True) (fun W => LogM (W : Matrix (Fin N) (Fin N) ℂ)) U' (G.lbMap c hc) A' =
      PairConcrete.remMap G.T (fun _ => True) (fun W => LogM (W : Matrix (Fin N) (Fin N) ℂ)) U c A := by
  have hqn := hq.2.2.1
  have hlat := G.lbond_inLat c
  have hlat' := G.lbond_inLat' c hc
  have hj := hcB.1
  have hrad := G.radL_le_Pq1 hj
  have hPn : G.S.L ^ (G.mw + (q.1 : ℕ)) ≤ G.S.L ^ (G.mw + G.n) := Nat.pow_le_pow_right G.S.Lpos (by omega)
  have hNz : (40 : ℤ) * ((G.S.L ^ (G.mw + (q.1 : ℕ)) : ℕ) : ℤ) < (SequenceAverages.N0 G.T : ℤ) := by
    have := G.hsm40
    have h : 40 * G.S.L ^ (G.mw + (q.1 : ℕ)) < SequenceAverages.N0 G.T := by
      show 40 * G.S.L ^ (G.mw + (q.1 : ℕ)) < SequenceAverages.N0 (walkSeq G.S G.n G.mw G.hmw G.hC); omega
    exact_mod_cast h
  have hNz' : (40 : ℤ) * ((G.S.L ^ (G.mw + (q.1 : ℕ)) : ℕ) : ℤ) < (SequenceAverages.N0 G.T' : ℤ) := by
    have := G.hsm40'
    have h : 40 * G.S.L ^ (G.mw + (q.1 : ℕ)) < SequenceAverages.N0 G.T' := by
      show 40 * G.S.L ^ (G.mw + (q.1 : ℕ)) < SequenceAverages.N0 (walkSeq G.S' G.n G.mw G.hmw' G.hC'); omega
    exact_mod_cast h
  have h3 := G.hρB3 _ hqn
  have h9 := G.hρB9 _ hqn
  have hL1 : (1 : ℤ) ≤ ((G.S.L ^ (G.mw + (q.1 : ℕ)) : ℕ) : ℤ) := by exact_mod_cast Nat.one_le_pow _ _ G.S.Lpos
  have hTz : (SequenceAverages.N0 G.T : ℤ) = (SequenceAverages.N0 (walkSeq G.S G.n G.mw G.hmw G.hC) : ℤ) := rfl
  have hTz' : (SequenceAverages.N0 G.T' : ℤ) = (SequenceAverages.N0 (walkSeq G.S' G.n G.mw G.hmw' G.hC') : ℤ) :=
    rfl
  have hradz : ((radL (SequenceAverages.hS G.T) c.1.1 0 : ℕ) : ℤ) ≤ ((G.S.L ^ (G.mw + (q.1 : ℕ)) : ℕ) : ℤ) := by
    exact_mod_cast hrad
  have hbox := G.box_gen hq hcB.2 (r := ((radL (SequenceAverages.hS G.T) c.1.1 0 : ℕ) : ℤ)) (by omega)
  have hkT : c.1.1 ≤ G.T.k := c.property.1
  have hkT' : c.1.1 ≤ G.T'.k := by have := G.hk; have : c.1.1 ≤ G.S.k := hkT; show c.1.1 ≤ G.S'.k; omega
  have e1 : upN (SequenceAverages.hS G.T) G.T.mT G.T.k c.1.1
      (SequenceAverages.crd G.T c.1.1 (G.T.ef (initialFine G.T c))) = initialFine G.T c :=
    upN_crd G.T c.1.1 hkT _ hlat
  have e2 : upN (SequenceAverages.hS G.T') G.T'.mT G.T'.k c.1.1
      (SequenceAverages.crd G.T' c.1.1 (G.T'.ef (G.τ.map (initialFine G.T c)))) = G.τ.map (initialFine G.T c) :=
    upN_crd G.T' c.1.1 hkT' _ hlat'
  rw [remMap_bond, remMap_bond, G.initialFine_lbMap]
  show PairConcrete.Bseq (SequenceAverages.hS G.T') G.T'.mT G.T'.k _ _ U' (PairConcrete.aC G.T' • A') c.1.1 (G.τ.σ c.1.2.2)
      (SequenceAverages.crd G.T' c.1.1 (G.T'.ef (G.τ.map (initialFine G.T c)))) = _
  have key := Bseq_agreeP₂ (σ := G.τ.σ) (SequenceAverages.hS G.T) (SequenceAverages.hS G.T') G.hS_eq U U' (PairConcrete.aC G.T • A) (PairConcrete.aC G.T' • A') c.1.1
    hkT hkT' (SequenceAverages.crd G.T c.1.1 (G.T.ef (initialFine G.T c)))
    (SequenceAverages.crd G.T' c.1.1 (G.T'.ef (G.τ.map (initialFine G.T c)))) 0 (by
      rw [e1, e2]
      exact G.τ.agreeP_of_box hc hbox (by omega) (by omega)) (fun v hv μ => by
      rw [e1, e2]
      simp only [Pi.smul_apply, G.aC_eq, hA v hv μ]) hrem 0 (fun i => by simp) c.1.2.2
  have hz : (0 : Fin 4 → ℤ) ∘ G.τ.σ.symm = 0 := rfl
  rwa [hz, ofs_zero, ofs_zero] at key

/-- **`A ↦ B^{(j)}(c)` depends on the form on the fine box of the radius `radL_j 0`**, `j` the scale of the bond, around
the initial site of a bond of the layers. -/
theorem remMap_self [NeZero N] (U : Config N (SequenceAverages.N0 G.T)) (c : LBond G.T)
    (A A' : Form1 N (SequenceAverages.N0 G.T))
    (hA : ∀ v : Fin 4 → ℤ, (∀ i, |v i| ≤ (radL (SequenceAverages.hS G.T) c.1.1 0 : ℤ)) → ∀ μ,
      A' μ (ofs (initialFine G.T c) v) = A μ (ofs (initialFine G.T c) v)) :
    PairConcrete.remMap G.T (fun _ => True) (fun W => LogM (W : Matrix (Fin N) (Fin N) ℂ)) U c A' =
      PairConcrete.remMap G.T (fun _ => True) (fun W => LogM (W : Matrix (Fin N) (Fin N) ℂ)) U c A := by
  have hlat := G.lbond_inLat c
  have hkT : c.1.1 ≤ G.T.k := c.property.1
  have e1 : upN (SequenceAverages.hS G.T) G.T.mT G.T.k c.1.1
      (SequenceAverages.crd G.T c.1.1 (G.T.ef (initialFine G.T c))) = initialFine G.T c :=
    upN_crd G.T c.1.1 hkT _ hlat
  rw [remMap_bond, remMap_bond]
  have key := Bseq_agree (SequenceAverages.hS G.T) (fun _ => True)
    (fun W => LogM (W : Matrix (Fin N) (Fin N) ℂ)) U U (PairConcrete.aC G.T • A) (PairConcrete.aC G.T • A') c.1.1
    hkT hkT (SequenceAverages.crd G.T c.1.1 (G.T.ef (initialFine G.T c)))
    (SequenceAverages.crd G.T c.1.1 (G.T.ef (initialFine G.T c))) 0 (fun _ _ _ => rfl) (fun v hv μ => by
      rw [e1]
      simp only [Pi.smul_apply, hA v hv μ]) 0 (fun i => by simp) c.1.2.2
  rwa [ofs_zero] at key

/-- **The transport of a form on the fine box around the initial site of a bond near a cube with `CubeOK`**, of the
radius `radL_j 0`, `j` the scale of the bond. -/
lemma tF_box [NeZero N] {U : Config N (SequenceAverages.N0 G.T)} {U' : Config N (SequenceAverages.N0 G.T')}
    {q : Cube G.T G.hM G.hR} (hq : G.CubeOK U U' q) (c : LBond G.T) (hc : initialFine G.T c ∈ G.X)
    (hcB : G.NearB q c)
    (A : Form1 N (SequenceAverages.N0 G.T)) :
    ∀ v : Fin 4 → ℤ, (∀ i, |v i| ≤ (radL (SequenceAverages.hS G.T) c.1.1 0 : ℤ)) → ∀ μ,
      G.τ.transportF1 G.X A (G.τ.σ μ) (ofs (G.τ.map (initialFine G.T c)) (v ∘ G.τ.σ.symm)) = A μ (ofs (initialFine G.T c) v) := by
  have hqn := hq.2.2.1
  have hj := hcB.1
  have hrad := G.radL_le_Pq1 hj
  have hPn : G.S.L ^ (G.mw + (q.1 : ℕ)) ≤ G.S.L ^ (G.mw + G.n) := Nat.pow_le_pow_right G.S.Lpos (by omega)
  have hNz : (40 : ℤ) * ((G.S.L ^ (G.mw + (q.1 : ℕ)) : ℕ) : ℤ) < (SequenceAverages.N0 G.T : ℤ) := by
    have := G.hsm40
    have h : 40 * G.S.L ^ (G.mw + (q.1 : ℕ)) < SequenceAverages.N0 G.T := by
      show 40 * G.S.L ^ (G.mw + (q.1 : ℕ)) < SequenceAverages.N0 (walkSeq G.S G.n G.mw G.hmw G.hC); omega
    exact_mod_cast h
  have hNz' : (40 : ℤ) * ((G.S.L ^ (G.mw + (q.1 : ℕ)) : ℕ) : ℤ) < (SequenceAverages.N0 G.T' : ℤ) := by
    have := G.hsm40'
    have h : 40 * G.S.L ^ (G.mw + (q.1 : ℕ)) < SequenceAverages.N0 G.T' := by
      show 40 * G.S.L ^ (G.mw + (q.1 : ℕ)) < SequenceAverages.N0 (walkSeq G.S' G.n G.mw G.hmw' G.hC'); omega
    exact_mod_cast h
  have h3 := G.hρB3 _ hqn
  have h9 := G.hρB9 _ hqn
  have hradz : ((radL (SequenceAverages.hS G.T) c.1.1 0 : ℕ) : ℤ) ≤ ((G.S.L ^ (G.mw + (q.1 : ℕ)) : ℕ) : ℤ) := by
    exact_mod_cast hrad
  have hbox := G.box_gen hq hcB.2 (r := ((radL (SequenceAverages.hS G.T) c.1.1 0 : ℕ) : ℤ)) (by omega)
  intro v hv μ
  have hs : ∀ i, 2 * |v i| < (SequenceAverages.N0 G.T : ℤ) := fun i => by have := hv i; omega
  have hs' : ∀ i, 2 * |v i| < (SequenceAverages.N0 G.T' : ℤ) := fun i => by have := hv i; omega
  rw [← G.τ.map_ofs hc (hbox v hv).1 hs hs', GridMap.transportF1_apply]
  exact G.τ.transportL_map_mem (A μ) (hbox v hv).1 (hbox v hv).1

/-- **`𝖢^{(2)}` at the image of a bond near a cube with `CubeOK`** is `𝖢^{(2)}` at the bond, on pairs of forms which
agree on the fine boxes of the radius `radL_n 0` around the initial site and its image. -/
theorem C2_near [NeZero N] {U : Config N (SequenceAverages.N0 G.T)} {U' : Config N (SequenceAverages.N0 G.T')}
    {q : Cube G.T G.hM G.hR} (hq : G.CubeOK U U' q) (c : LBond G.T) (hc : initialFine G.T c ∈ G.X)
    (hcB : G.NearB q c)
    (A₁ A₂ : Form1 N (SequenceAverages.N0 G.T)) (A₁' A₂' : Form1 N (SequenceAverages.N0 G.T'))
    (h₁ : ∀ v : Fin 4 → ℤ, (∀ i, |v i| ≤ (radL (SequenceAverages.hS G.T) c.1.1 0 : ℤ)) → ∀ μ,
      A₁' (G.τ.σ μ) (ofs (G.τ.map (initialFine G.T c)) (v ∘ G.τ.σ.symm)) = A₁ μ (ofs (initialFine G.T c) v))
    (h₂ : ∀ v : Fin 4 → ℤ, (∀ i, |v i| ≤ (radL (SequenceAverages.hS G.T) c.1.1 0 : ℤ)) → ∀ μ,
      A₂' (G.τ.σ μ) (ofs (G.τ.map (initialFine G.T c)) (v ∘ G.τ.σ.symm)) = A₂ μ (ofs (initialFine G.T c) v)) :
    PairConcrete.C2 G.T' (fun _ => True) (fun W => LogM (W : Matrix (Fin N) (Fin N) ℂ)) U' A₁' A₂' (G.lbMap c hc) =
      PairConcrete.C2 G.T (fun _ => True) (fun W => LogM (W : Matrix (Fin N) (Fin N) ℂ)) U A₁ A₂ c := by
  have hqn := hq.2.2.1
  have hrad := G.radL_le_Pq1 (hcB.1)
  have hPn : G.S.L ^ (G.mw + (q.1 : ℕ)) ≤ G.S.L ^ (G.mw + G.n) := Nat.pow_le_pow_right G.S.Lpos (by omega)
  have hNz : (40 : ℤ) * ((G.S.L ^ (G.mw + (q.1 : ℕ)) : ℕ) : ℤ) < (SequenceAverages.N0 G.T : ℤ) := by
    have := G.hsm40
    have h : 40 * G.S.L ^ (G.mw + (q.1 : ℕ)) < SequenceAverages.N0 G.T := by
      show 40 * G.S.L ^ (G.mw + (q.1 : ℕ)) < SequenceAverages.N0 (walkSeq G.S G.n G.mw G.hmw G.hC); omega
    exact_mod_cast h
  have hNz' : (40 : ℤ) * ((G.S.L ^ (G.mw + (q.1 : ℕ)) : ℕ) : ℤ) < (SequenceAverages.N0 G.T' : ℤ) := by
    have := G.hsm40'
    have h : 40 * G.S.L ^ (G.mw + (q.1 : ℕ)) < SequenceAverages.N0 G.T' := by
      show 40 * G.S.L ^ (G.mw + (q.1 : ℕ)) < SequenceAverages.N0 (walkSeq G.S' G.n G.mw G.hmw' G.hC'); omega
    exact_mod_cast h
  have hradz : ((radL (SequenceAverages.hS G.T) c.1.1 0 : ℕ) : ℤ) ≤ ((G.S.L ^ (G.mw + (q.1 : ℕ)) : ℕ) : ℤ) := by
    exact_mod_cast hrad
  have hL0 : (0 : ℤ) ≤ ((G.S.L ^ (G.mw + (q.1 : ℕ)) : ℕ) : ℤ) := by positivity
  have hRn : 2 * ((radL (SequenceAverages.hS G.T) c.1.1 0 : ℕ) : ℤ) < (SequenceAverages.N0 G.T : ℤ) := by omega
  have hRn' : 2 * ((radL (SequenceAverages.hS G.T) c.1.1 0 : ℕ) : ℤ) < (SequenceAverages.N0 G.T' : ℤ) := by omega
  -- the two maps and the pull-backs between the boxes
  obtain ⟨R, hR⟩ : ∃ R, R = radL (SequenceAverages.hS G.T) c.1.1 0 := ⟨_, rfl⟩
  rw [← hR] at hRn hRn' h₁ h₂
  set y := initialFine G.T c with hy
  set y' := G.τ.map y with hy'
  set f := PairConcrete.remMap G.T (fun _ => True) (fun W => LogM (W : Matrix (Fin N) (Fin N) ℂ)) U c with hf
  set g := PairConcrete.remMap G.T' (fun _ => True) (fun W => LogM (W : Matrix (Fin N) (Fin N) ℂ)) U'
    (G.lbMap c hc) with hg
  let π := LinearMap.toContinuousLinearMap (locPull (N := N) y y R)
  have hπ : ∀ x, π x = locPull y y R x := fun _ => rfl
  have hfπ : ∀ x, f x = f (π x) := fun x => (G.remMap_self U c x _ fun v hv μ => by
    rw [hπ]
    exact locPull_ofs y y R hRn x v (hR ▸ hv) μ).symm
  have hππ : ∀ x, π (π x) = π x := fun x => by
    simp only [hπ]
    rw [locPull_comp y y y R hRn]
  have d3 : ∀ a b, fderiv ℂ (fderiv ℂ f) 0 a b = fderiv ℂ (fderiv ℂ f) 0 (π a) (π b) := fun a b =>
    fderiv2_of_comp_idem f f π (ContinuousLinearMap.id ℂ _) hfπ (fun _ => rfl) (fun x => hππ x) (fun x => hππ x) a b
  show (((2 * (G.lbMap c hc).ac : ℝ) : ℂ))⁻¹ • fderiv ℂ (fderiv ℂ g) 0 A₁' A₂' =
    (((2 * c.ac : ℝ) : ℂ))⁻¹ • fderiv ℂ (fderiv ℂ f) 0 A₁ A₂
  rw [G.ac_lbMap c hc]
  refine congrArg _ ?_
  rcases G.levGood_init hq c hcB with hσ | hgood
  swap
  · -- the two maps correspond near `0` along the permutation, and the first is analytic at `0`
    let ρ := LinearMap.toContinuousLinearMap (locPullP (N := N) G.τ.σ y y' R)
    have hρ : ∀ x, ρ x = locPullP G.τ.σ y y' R x := fun _ => rfl
    have hkT : c.1.1 ≤ G.T.k := c.property.1
    have ha0 : Filter.Tendsto (fun x : Form1 N (SequenceAverages.N0 G.T) => PairConcrete.aC G.T • x) (nhds 0) (nhds 0) := by
      have h := (continuous_const_smul (PairConcrete.aC G.T)).tendsto (0 : Form1 N (SequenceAverages.N0 G.T))
      rwa [smul_zero] at h
    have hρ0 : Filter.Tendsto ρ (nhds 0) (nhds 0) := by
      have h := ρ.continuous.tendsto 0
      rwa [map_zero] at h
    have hev := (ha0.comp hρ0).eventually (eventually_remBox (SequenceAverages.hS G.T) U c.1.1 hkT _ 0 hgood)
    have hfg : g =ᶠ[nhds 0] fun x => f (ρ x) := by
      filter_upwards [hev] with x hx
      exact G.remMap_near hq c hc hcB (ρ x) x (fun v hv μ => by
        rw [hρ]
        exact (locPullP_ofs G.τ.σ y y' R hRn x v (hR ▸ hv) μ).symm) (Or.inr hx)
    have hcone := cone_of_levGood (SequenceAverages.hS G.T) U c.1.1 hkT _ 0 hgood 0 (fun i => by simp) c.1.2.2
    rw [ofs_zero] at hcone
    have hB := PairConcrete.analyticAt_Bseq U c.1.1 hkT c.1.2.2 _ hcone
    have hfa : AnalyticAt ℂ f 0 := by
      have h1 : AnalyticAt ℂ (fun x : Form1 N (SequenceAverages.N0 G.T) => PairConcrete.aC G.T • x) 0 :=
        (PairConcrete.aC G.T • ContinuousLinearMap.id ℂ (Form1 N (SequenceAverages.N0 G.T))).analyticAt 0
      have h2 := AnalyticAt.comp_of_eq hB h1 (smul_zero _)
      refine h2.congr (Filter.Eventually.of_forall fun x => ?_)
      exact (remMap_bond G.T _ _ U c x).symm
    rw [fderiv2_of_eventually_comp hfa.contDiffAt hfg, d3 A₁ A₂]
    have e₁ : ρ A₁' = π A₁ := by rw [hρ, hπ]; exact locPullP_congr G.τ.σ y y' R h₁
    have e₂ : ρ A₂' = π A₂ := by rw [hρ, hπ]; exact locPullP_congr G.τ.σ y y' R h₂
    rw [e₁, e₂]
  -- without a permutation the two maps are each other's composites with the pull-backs
  have h₁' : ∀ v : Fin 4 → ℤ, (∀ i, |v i| ≤ (R : ℤ)) → ∀ μ, A₁' μ (ofs y' v) = A₁ μ (ofs y v) := fun v hv μ => by
    have h := h₁ v hv μ
    rw [hσ] at h
    exact h
  have h₂' : ∀ v : Fin 4 → ℤ, (∀ i, |v i| ≤ (R : ℤ)) → ∀ μ, A₂' μ (ofs y' v) = A₂ μ (ofs y v) := fun v hv μ => by
    have h := h₂ v hv μ
    rw [hσ] at h
    exact h
  let ρ := LinearMap.toContinuousLinearMap (locPull (N := N) y y' R)
  let ς := LinearMap.toContinuousLinearMap (locPull (N := N) y' y R)
  have hρ : ∀ x, ρ x = locPull y y' R x := fun _ => rfl
  have hς : ∀ x, ς x = locPull y' y R x := fun _ => rfl
  have hgρ : ∀ x, g x = f (ρ x) := fun x => G.remMap_near hq c hc hcB _ x (fun v hv μ => by
    rw [hρ, hσ]
    exact (locPull_ofs y y' R hRn x v (hR ▸ hv) μ).symm) (Or.inl hσ)
  have hfσ : ∀ x, f x = g (ς x) := fun x => (G.remMap_near hq c hc hcB x _ (fun v hv μ => by
    rw [hς, hσ]
    exact locPull_ofs y' y R hRn' x v (hR ▸ hv) μ) (Or.inl hσ)).symm
  have hQ : ∀ x, ς (ρ (ς (ρ x))) = ς (ρ x) := fun x => by
    simp only [hρ, hς]
    rw [locPull_comp y' y y' R hRn, locPull_comp y' y y' R hRn, locPull_comp y' y' y' R hRn']
  have hP : ∀ x, ρ (ς (ρ (ς x))) = ρ (ς x) := fun x => by
    simp only [hρ, hς]
    rw [locPull_comp y y' y R hRn', locPull_comp y y' y R hRn', locPull_comp y y y R hRn]
  have d2 := fderiv2_of_comp_idem f g ρ ς hgρ hfσ hQ hP A₁' A₂'
  have e₁ : ρ A₁' = π A₁ := by rw [hρ, hπ]; exact locPull_congr y y' R h₁'
  have e₂ : ρ A₂' = π A₂ := by rw [hρ, hπ]; exact locPull_congr y y' R h₂'
  rw [d2, e₁, e₂, ← d3]

end WGrid

end GridMaps
end CoreLean
