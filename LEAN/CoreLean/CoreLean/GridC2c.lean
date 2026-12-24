module

public import CoreLean.GridC2b

@[expose] public section

/-! # `Δ^{(2)}_w` under grid maps

The entries of `Δ^{(2)}_wA` are read off from its pairing with the forms concentrated on one bond, which by the
definition of `Δ^{(2)}_w` as a symmetrisation is `½((w, 𝖢^{(2)}(A, sgl))_w + (w, 𝖢^{(2)}(sgl, A))_w)` up to the factor
`2` of the data functional (`delta2w_entry`; no symmetry of `𝖢^{(2)}`, hence no differentiability, is used). For data
`w` on the bonds with their initial site within `2L^{m_w+n}` of the centre of a cube with `CubeOK`, the pairings of the
transported data with `𝖢^{(2)}` of the transported forms are the pairings at the bonds (`pairLB_transport`, `C2_near`);
at a bond outside `τ(X)` the concentrated form vanishes on the boxes of the image bonds. So `Δ^{(2)}` commutes with the
transports (`delta2w_transport`).
* `delta2w_entry`, `WGrid.sgl_box_zero`, `WGrid.delta2w_transport`. -/

open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean
namespace GridMaps

open Lattices WalkLocal WalkFamilies WalkBridge PartitionUnity RetainedUnit LatticePaths SmallFieldDecay
  CompressedInverse SmallFieldBlocks Blocks SequenceIndex BlockFormDirichlet.LayerBump MultiscaleAverages

variable {N : ℕ} [NeZero N]

/-- **The entries of `Δ^{(2)}_wA`** from the data functional of `𝖢^{(2)}` against the forms concentrated on one bond. -/
lemma delta2w_entry {S : SeqDom} (U : Config N (SequenceAverages.N0 S)) (w : LBond S → Matrix (Fin N) (Fin N) ℂ)
    (A : Form1 N (SequenceAverages.N0 S)) (i : Fin 4) (x : Site (SequenceAverages.N0 S)) (a b : Fin N) :
    WalkFamilies.delta2w U w A i x a b = (N : ℂ) * ((((SequenceAverages.a0 S : ℝ) : ℂ) ^ 4)⁻¹ * ((2 : ℂ)⁻¹ *
      (dataFunctional w (PairConcrete.C2 S (fun _ => True) (fun W => LogM (W : Matrix (Fin N) (Fin N) ℂ)) U A
          (SFBounds.sgl S i x (Matrix.single b a 1))) +
        dataFunctional w (PairConcrete.C2 S (fun _ => True) (fun W => LogM (W : Matrix (Fin N) (Fin N) ℂ)) U
          (SFBounds.sgl S i x (Matrix.single b a 1)) A)))) := by
  have h := WalkFamilies.pairForm1_sgl (WalkFamilies.delta2w U w A) i x (Matrix.single b a 1)
  have h2 : ConcretePairing.pairForm1 ((SequenceAverages.a0 S : ℝ) : ℂ) (SFBounds.sgl S i x (Matrix.single b a 1))
      (WalkFamilies.delta2w U w A) = (2 : ℂ)⁻¹ *
      (dataFunctional w (PairConcrete.C2 S (fun _ => True) (fun W => LogM (W : Matrix (Fin N) (Fin N) ℂ)) U A
          (SFBounds.sgl S i x (Matrix.single b a 1))) +
        dataFunctional w (PairConcrete.C2 S (fun _ => True) (fun W => LogM (W : Matrix (Fin N) (Fin N) ℂ)) U
          (SFBounds.sgl S i x (Matrix.single b a 1)) A)) := by
    rw [ConcretePairing.pairForm1_symm]
    exact PairConcrete.symOp_spec _ _
  rw [h2, ntr, Matrix.trace_single_mul, one_smul] at h
  rw [h]
  have hN : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.2 (NeZero.ne N)
  have ha : ((SequenceAverages.a0 S : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 (SequenceAverages.a0_pos S).ne'
  field_simp

namespace WGrid

variable (G : WGrid)

/-- **A form concentrated on a bond outside `τ(X)` vanishes on the image of the box** around the initial site of a bond
near a cube with `CubeOK`. -/
lemma sgl_box_zero {U : Config N (SequenceAverages.N0 G.T)} {U' : Config N (SequenceAverages.N0 G.T')}
    {q : Cube G.T G.hM G.hR} (hq : G.CubeOK U U' q) (c : LBond G.T) (hc : initialFine G.T c ∈ G.X)
    (hcB : G.NearB q c)
    (i : Fin 4) {x' : Site (SequenceAverages.N0 G.T')} (hx' : ¬ ∃ x, x ∈ G.X ∩ G.X ∧ G.τ.map x = x')
    (E : Matrix (Fin N) (Fin N) ℂ) :
    ∀ v : Fin 4 → ℤ, (∀ i, |v i| ≤ (radL (SequenceAverages.hS G.T) c.1.1 0 : ℤ)) → ∀ μ,
      SFBounds.sgl G.T' i x' E (G.τ.σ μ) (ofs (G.τ.map (initialFine G.T c)) (v ∘ G.τ.σ.symm)) =
        (0 : Form1 N (SequenceAverages.N0 G.T)) μ (ofs (initialFine G.T c) v) := by
  have hqn := hq.2.2.1
  have hrad := G.radL_le_Pq1 hcB.1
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
  have h9 := G.hρB9 _ hqn
  have hradz : ((radL (SequenceAverages.hS G.T) c.1.1 0 : ℕ) : ℤ) ≤ ((G.S.L ^ (G.mw + (q.1 : ℕ)) : ℕ) : ℤ) := by
    exact_mod_cast hrad
  have hbox := G.box_gen hq hcB.2 (r := ((radL (SequenceAverages.hS G.T) c.1.1 0 : ℕ) : ℤ)) (by omega)
  intro v hv μ
  have hs : ∀ i, 2 * |v i| < (SequenceAverages.N0 G.T : ℤ) := fun i => by have := hv i; omega
  have hs' : ∀ i, 2 * |v i| < (SequenceAverages.N0 G.T' : ℤ) := fun i => by have := hv i; omega
  have hwX := (hbox v hv).1
  rw [← G.τ.map_ofs hc hwX hs hs']
  simp only [SFBounds.sgl]
  have hne : ¬ (G.τ.σ μ = i ∧ G.τ.map (ofs (initialFine G.T c) v) = x') := by
    rintro ⟨-, h⟩
    exact hx' ⟨_, ⟨hwX, hwX⟩, h⟩
  rw [ite_eq_right_of_eq_false _ _ (eq_false hne)]
  rfl

/-- **`Δ^{(2)}_w` commutes with the transports** for data `w` on the bonds with their initial site within `2L^{m_w+n}`
of the centre of a cube with `CubeOK`. -/
theorem delta2w_transport {U : Config N (SequenceAverages.N0 G.T)} {U' : Config N (SequenceAverages.N0 G.T')}
    {q : Cube G.T G.hM G.hR} (hq : G.CubeOK U U' q) (w : LBond G.T → Matrix (Fin N) (Fin N) ℂ)
    (hw : ∀ c, w c ≠ 0 →
      ∀ i, |(initialFine G.T c i - ciSite q i).valMinAbs| ≤ 2 * ((G.S.L ^ (G.mw + (q.1 : ℕ)) : ℕ) : ℤ))
    (A : Form1 N (SequenceAverages.N0 G.T)) :
    WalkFamilies.delta2w U' (G.transportD w) (G.τ.transportF1 G.X A) =
      G.τ.transportF1 G.X (WalkFamilies.delta2w U w A) := by
  have hwB : ∀ c, w c ≠ 0 → G.NearB q c := fun c hc => ⟨G.lbond_scale_near hq c (hw c hc), fun i =>
    (hw c hc i).trans (by have : (0 : ℤ) ≤ ((G.S.L ^ (G.mw + (q.1 : ℕ)) : ℕ) : ℤ) := by positivity
                          omega)⟩
  funext i' x'
  obtain ⟨i, rfl⟩ := G.τ.σ.surjective i'
  rw [GridMap.transportF1_apply]
  ext a b
  rw [delta2w_entry]
  show _ = G.τ.transportL G.X (WalkFamilies.delta2w U w A i) x' a b
  by_cases hx' : ∃ x, x ∈ G.X ∩ G.X ∧ G.τ.map x = x'
  · obtain ⟨x, ⟨hx, -⟩, rfl⟩ := hx'
    have p1 : SequenceIndex.pairLB G.T' N (G.transportD w)
        (PairConcrete.C2 G.T' (fun _ => True) (fun W => LogM (W : Matrix (Fin N) (Fin N) ℂ)) U'
          (G.τ.transportF1 G.X A) (SFBounds.sgl G.T' (G.τ.σ i) (G.τ.map x) (Matrix.single b a 1))) =
        SequenceIndex.pairLB G.T N w
        (PairConcrete.C2 G.T (fun _ => True) (fun W => LogM (W : Matrix (Fin N) (Fin N) ℂ)) U A
          (SFBounds.sgl G.T i x (Matrix.single b a 1))) := by
      rw [← G.sgl_transport i hx]
      exact G.pairLB_transport hq w _ _ hwB fun c hc hc0 =>
        G.C2_near hq c hc hc0 _ _ _ _ (G.tF_box hq c hc hc0 A) (G.tF_box hq c hc hc0 _)
    have p2 : SequenceIndex.pairLB G.T' N (G.transportD w)
        (PairConcrete.C2 G.T' (fun _ => True) (fun W => LogM (W : Matrix (Fin N) (Fin N) ℂ)) U'
          (SFBounds.sgl G.T' (G.τ.σ i) (G.τ.map x) (Matrix.single b a 1)) (G.τ.transportF1 G.X A)) =
        SequenceIndex.pairLB G.T N w
        (PairConcrete.C2 G.T (fun _ => True) (fun W => LogM (W : Matrix (Fin N) (Fin N) ℂ)) U
          (SFBounds.sgl G.T i x (Matrix.single b a 1)) A) := by
      rw [← G.sgl_transport i hx]
      exact G.pairLB_transport hq w _ _ hwB fun c hc hc0 =>
        G.C2_near hq c hc hc0 _ _ _ _ (G.tF_box hq c hc hc0 _) (G.tF_box hq c hc hc0 A)
    rw [G.τ.transportL_map_mem _ hx hx, delta2w_entry]
    simp only [WalkFamilies.dataFunctional_eq, p1, p2, G.a0_eq]
  · rw [G.τ.transportL_nmem _ hx']
    have p1 : SequenceIndex.pairLB G.T' N (G.transportD w)
        (PairConcrete.C2 G.T' (fun _ => True) (fun W => LogM (W : Matrix (Fin N) (Fin N) ℂ)) U'
          (G.τ.transportF1 G.X A) (SFBounds.sgl G.T' (G.τ.σ i) x' (Matrix.single b a 1))) = 0 := by
      rw [G.pairLB_transport hq w 0 _ hwB fun c hc hc0 => ?_, map_zero]
      rw [G.C2_near hq c hc hc0 A 0 _ _ (G.tF_box hq c hc hc0 A) (G.sgl_box_zero hq c hc hc0 (G.τ.σ i) hx' _), map_zero]
    have p2 : SequenceIndex.pairLB G.T' N (G.transportD w)
        (PairConcrete.C2 G.T' (fun _ => True) (fun W => LogM (W : Matrix (Fin N) (Fin N) ℂ)) U'
          (SFBounds.sgl G.T' (G.τ.σ i) x' (Matrix.single b a 1)) (G.τ.transportF1 G.X A)) = 0 := by
      rw [G.pairLB_transport hq w 0 _ hwB fun c hc hc0 => ?_, map_zero]
      rw [G.C2_near hq c hc hc0 0 A _ _ (G.sgl_box_zero hq c hc hc0 (G.τ.σ i) hx' _) (G.tF_box hq c hc hc0 A), map_zero]
      rfl
    simp only [WalkFamilies.dataFunctional_eq, p1, p2, mul_zero, add_zero]
    rfl

end WGrid

end GridMaps
end CoreLean
