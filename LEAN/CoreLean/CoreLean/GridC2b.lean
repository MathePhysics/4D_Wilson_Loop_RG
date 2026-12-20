import CoreLean.GridC2a

/-! # `B^{(j)}(c)` and `𝖢^{(2)}` at the image bonds under grid maps

At a bond of the layers whose initial site lies within `2L^{m_w+n}` of the centre of a cube with `CubeOK`, the map
`A ↦ B^{(j)}(c)` of the second sequence at the image bond is that of the first sequence on agreeing `1`-forms
(`remMap_near`, from `Bseq_agree₂`), and it depends on the form on the fine box of the radius `radL_n 0` only
(`remMap_self`). The maps of the two sequences are each other's composites with the local pull-backs between the boxes
around the initial site and its image, whose round trips are idempotent, so their second derivatives at `0`
correspond (`fderiv2_of_comp_idem`), and `𝖢^{(2)}` at the image bond is `𝖢^{(2)}` at the bond on agreeing forms
(`C2_near`).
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

namespace WGrid

variable (G : WGrid)

/-- **`A ↦ B^{(j)}(c)` at the image of a bond near a cube with `CubeOK`** is the map at the bond, on forms which agree
on the fine boxes of the radius `radL_j 0`, `j` the scale of the bond, around the initial site and its image. -/
theorem remMap_near [NeZero N] {U : Config N (SequenceAverages.N0 G.T)} {U' : Config N (SequenceAverages.N0 G.T')}
    {q : Cube G.T G.hM G.hR} (hq : G.CubeOK U U' q) (c : LBond G.T) (hc : initialFine G.T c ∈ G.X)
    (hcB : G.NearB q c)
    (A : Form1 N (SequenceAverages.N0 G.T)) (A' : Form1 N (SequenceAverages.N0 G.T'))
    (hA : ∀ v : Fin 4 → ℤ, (∀ i, |v i| ≤ (radL (SequenceAverages.hS G.T) c.1.1 0 : ℤ)) → ∀ μ,
      A' μ (ofs (G.τ.map (initialFine G.T c)) v) = A μ (ofs (initialFine G.T c) v)) :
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
  show PairConcrete.Bseq (SequenceAverages.hS G.T') G.T'.mT G.T'.k _ _ U' (PairConcrete.aC G.T' • A') c.1.1 c.1.2.2
      (SequenceAverages.crd G.T' c.1.1 (G.T'.ef (G.τ.map (initialFine G.T c)))) = _
  have key := Bseq_agree₂ (SequenceAverages.hS G.T) (SequenceAverages.hS G.T') G.hS_eq (fun _ => True)
    (fun W => LogM (W : Matrix (Fin N) (Fin N) ℂ)) U U' (PairConcrete.aC G.T • A) (PairConcrete.aC G.T' • A') c.1.1
    hkT hkT' (SequenceAverages.crd G.T c.1.1 (G.T.ef (initialFine G.T c)))
    (SequenceAverages.crd G.T' c.1.1 (G.T'.ef (G.τ.map (initialFine G.T c)))) 0 (by
      rw [e1, e2]
      exact G.τ.agreeOn_of_box hc hbox (by omega) (by omega)) (fun v hv μ => by
      rw [e1, e2]
      simp only [Pi.smul_apply, G.aC_eq, hA v hv μ]) 0 (fun i => by simp) c.1.2.2
  rwa [ofs_zero, ofs_zero] at key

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
      G.τ.transportF1 G.X A μ (ofs (G.τ.map (initialFine G.T c)) v) = A μ (ofs (initialFine G.T c) v) := by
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
  rw [← G.τ.map_ofs hc (hbox v hv).1 hs hs']
  exact G.τ.transportL_map_mem (A μ) (hbox v hv).1 (hbox v hv).1

/-- **`𝖢^{(2)}` at the image of a bond near a cube with `CubeOK`** is `𝖢^{(2)}` at the bond, on pairs of forms which
agree on the fine boxes of the radius `radL_n 0` around the initial site and its image. -/
theorem C2_near [NeZero N] {U : Config N (SequenceAverages.N0 G.T)} {U' : Config N (SequenceAverages.N0 G.T')}
    {q : Cube G.T G.hM G.hR} (hq : G.CubeOK U U' q) (c : LBond G.T) (hc : initialFine G.T c ∈ G.X)
    (hcB : G.NearB q c)
    (A₁ A₂ : Form1 N (SequenceAverages.N0 G.T)) (A₁' A₂' : Form1 N (SequenceAverages.N0 G.T'))
    (h₁ : ∀ v : Fin 4 → ℤ, (∀ i, |v i| ≤ (radL (SequenceAverages.hS G.T) c.1.1 0 : ℤ)) → ∀ μ,
      A₁' μ (ofs (G.τ.map (initialFine G.T c)) v) = A₁ μ (ofs (initialFine G.T c) v))
    (h₂ : ∀ v : Fin 4 → ℤ, (∀ i, |v i| ≤ (radL (SequenceAverages.hS G.T) c.1.1 0 : ℤ)) → ∀ μ,
      A₂' μ (ofs (G.τ.map (initialFine G.T c)) v) = A₂ μ (ofs (initialFine G.T c) v)) :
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
  let ρ := LinearMap.toContinuousLinearMap (locPull (N := N) y y' R)
  let σ := LinearMap.toContinuousLinearMap (locPull (N := N) y' y R)
  let π := LinearMap.toContinuousLinearMap (locPull (N := N) y y R)
  have hρ : ∀ x, ρ x = locPull y y' R x := fun _ => rfl
  have hσ : ∀ x, σ x = locPull y' y R x := fun _ => rfl
  have hπ : ∀ x, π x = locPull y y R x := fun _ => rfl
  have hgρ : ∀ x, g x = f (ρ x) := fun x => G.remMap_near hq c hc hcB _ x fun v hv μ => by
    rw [hρ]
    exact (locPull_ofs y y' R hRn x v (hR ▸ hv) μ).symm
  have hfσ : ∀ x, f x = g (σ x) := fun x => (G.remMap_near hq c hc hcB x _ fun v hv μ => by
    rw [hσ]
    exact locPull_ofs y' y R hRn' x v (hR ▸ hv) μ).symm
  have hfπ : ∀ x, f x = f (π x) := fun x => (G.remMap_self U c x _ fun v hv μ => by
    rw [hπ]
    exact locPull_ofs y y R hRn x v (hR ▸ hv) μ).symm
  have hQ : ∀ x, σ (ρ (σ (ρ x))) = σ (ρ x) := fun x => by
    simp only [hρ, hσ]
    rw [locPull_comp y' y y' R hRn, locPull_comp y' y y' R hRn, locPull_comp y' y' y' R hRn']
  have hP : ∀ x, ρ (σ (ρ (σ x))) = ρ (σ x) := fun x => by
    simp only [hρ, hσ]
    rw [locPull_comp y y' y R hRn', locPull_comp y y' y R hRn', locPull_comp y y y R hRn]
  have hππ : ∀ x, π (π x) = π x := fun x => by
    simp only [hπ]
    rw [locPull_comp y y y R hRn]
  have d2 := fderiv2_of_comp_idem f g ρ σ hgρ hfσ hQ hP A₁' A₂'
  have d3 : ∀ a b, fderiv ℂ (fderiv ℂ f) 0 a b = fderiv ℂ (fderiv ℂ f) 0 (π a) (π b) := fun a b =>
    fderiv2_of_comp_idem f f π (ContinuousLinearMap.id ℂ _) hfπ (fun _ => rfl) (fun x => hππ x) (fun x => hππ x) a b
  have e₁ : ρ A₁' = π A₁ := by rw [hρ, hπ]; exact locPull_congr y y' R h₁
  have e₂ : ρ A₂' = π A₂ := by rw [hρ, hπ]; exact locPull_congr y y' R h₂
  show (((2 * (G.lbMap c hc).ac : ℝ) : ℂ))⁻¹ • fderiv ℂ (fderiv ℂ g) 0 A₁' A₂' =
    (((2 * c.ac : ℝ) : ℂ))⁻¹ • fderiv ℂ (fderiv ℂ f) 0 A₁ A₂
  rw [G.ac_lbMap c hc, d2, e₁, e₂, ← d3]

end WGrid

end GridMaps
end CoreLean
