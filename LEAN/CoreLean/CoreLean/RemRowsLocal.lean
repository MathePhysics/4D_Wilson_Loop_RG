module

public import CoreLean.RemVQuadDef
public import CoreLean.RemBprimeQLocal
public import CoreLean.RemRowGeom

@[expose] public section

/-! # The data on the rows of `Z(σ)` are local

`lem:remainder-local`(ii): the data `𝔟(Φ; A) = PΛB'(gA)` read on the rows of `Z(σ)` depend on the quadruple on `Y(σ)`
and on `A` at the bonds with both ends in `Y(σ)`. At a row of the layer `n` whose bond is `b₀(c₀)`, the cube of
`central_row_cube` has `□̃⁹ ⊂ Y(σ)` and the first ends of `c₀` and of its neighbours in `□̃⁵`, so their boxes lie in
`□̃⁶` (`box_of_lbc_enl`) and `Bprime_central_local_Q` applies with `Q = □̃⁹`; at the other rows `B' = B̃` at the bond,
whose first end is the point of the row, in `Z(σ) ⊂ Y(σ)`, and whose second end lies in `□̃⁹` (`row_end_mem`;
`rowsQ_local`). A bond whose block lies in a set of fine
sites has its point there (`levelPoint_mem_of_block`).
* `levelPoint_mem_of_block`, `row_end_mem`, `rowsQ_local`. -/

open scoped Matrix.Norms.L2Operator
open Filter Topology Metric

noncomputable section

namespace CoreLean
namespace RetainedUnit

open Lattices SeqDom SequenceAverages SequenceIndex RetainedGauge RetainedVariational MultiscaleAverages
  LatticePaths RelativeAverage AxialReference WalkLocal BlockFormDirichlet PairConcrete RemainderLocal BlockPaths
  AverageHolo ParamExp WalkFamilies WalkBridge

variable {N : ℕ} [NeZero N] {G : GaugeGroup N}

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ

/-- **The point of a block lies in every set of fine sites containing the block.** -/
lemma levelPoint_mem_of_block (S : SeqDom) {n : ℕ} (hn : n ≤ S.k) (z : Site (nn (hS S) S.mT S.k n))
    {Q : Set (Site (SequenceAverages.N0 S))} (hQ : blockN S n z ⊆ Q) :
    ∃ x ∈ Q, S.ef x = levelPoint S n z := by
  refine ⟨SFCov.ups (hS S) S.mT S.k n z, hQ ?_, ?_⟩
  · show dist (S.ef (SFCov.ups (hS S) S.mT S.k n z)) (levelPoint S n z) ≤ sp S.L S.k n / 2
    have e : S.ef (SFCov.ups (hS S) S.mT S.k n z) = levelPoint S n z := levelPoint_ups S hn z
    rw [e, dist_self]
    exact div_nonneg (Lattices.sp_pos (k := S.k) S.Lpos n).le (by norm_num)
  · exact levelPoint_ups S hn z

section Quad

variable (S : SeqDom) (n mw : ℕ) (hmw' : mw ≤ (oldSeq S n).mM) (hC : RetainedBaseCells (oldSeq S n) mw)

local notation "TT" => WalkFamilies.walkSeq S n mw hmw' hC

/-- **The second end of a bond of the layer `n` with its first end in `□̃⁴` lies in `□̃⁹`**: the cube has an index
`j ≥ n - 2` (`layer_scale`, `scale_of_enl`), so that `a_n ≤ L²a_j ≤ M_wa_j`. -/
lemma row_end_mem (hn : n < S.k) {hM : 12 ≤ (TT).L ^ (TT).mM} {hR : 12 * (TT).L ≤ (TT).R}
    {ΩD : Set (Tor (ellT (TT).L (TT).mT))} (hD : GridDirichlet (TT) hM hR ΩD) (h3L : 3 * S.L ≤ S.L ^ mw)
    {q : Cube (TT) hM hR} (hq : (toDomainsDirichlet _ hM hR hD).InD q) (c : LBond (TT)) (hsc : c.scale = n)
    (z : Site (nn (hS S) S.mT S.k n)) (hz : levelPoint S n z = c.val.2.1) (μ : Fin 4)
    {x : Site (SequenceAverages.N0 (TT))} (hx : x ∈ enl (S := TT) q 4) (hxe : (TT).ef x = c.val.2.1) :
    SFCov.ups (hS S) S.mT S.k n (z + unit _ μ) ∈ enl (S := TT) q 9 := by
  have hL3 : 3 ≤ (TT).L := (TT).three_le_L
  have hR' : 12 * (TT).L ≤ (TT).R := hR
  -- the index of the cube
  have hinj : Function.Injective (TT).ef := Lattices.emb_injective (TT).Lpos (SequenceAverages.N0_eq (TT))
  have hcx : LayerBump.initialFine (TT) c = x := hinj ((LayerBump.ef_initialFine (TT) c).trans hxe.symm)
  have hRM : 2 * ((TT).L : ℝ) ≤ (((TT).R * (TT).L ^ (TT).mM : ℕ) : ℝ) := by
    have h1 : 2 * (TT).L ≤ (TT).R * (TT).L ^ (TT).mM :=
      (by omega : 2 * (TT).L ≤ (TT).R).trans (Nat.le_mul_of_pos_right _ (by omega))
    exact_mod_cast h1
  have h1 := (layer_scale hRM c).2
  have h2 := (scale_of_enl hD hq (r := 4) (by omega) (by omega) hx).2
  rw [hcx, hsc] at h1
  have hj : n ≤ (q.1 : ℕ) + 2 := by omega
  -- `a_n ≤ M_wa_j`
  have hmw2 : 2 ≤ mw := by
    by_contra h
    have h' : S.L ^ mw ≤ S.L ^ 1 := Nat.pow_le_pow_right S.Lpos (by omega)
    have := S.Lpos
    rw [pow_one] at h'
    omega
  have hL1 : (1 : ℝ) ≤ (S.L : ℝ) := by exact_mod_cast S.Lpos
  have hsp : sp S.L S.k n ≤ sM (TT) q.1 := by
    show sp S.L S.k n ≤ ((S.L ^ mw : ℕ) : ℝ) * sp S.L S.k q.1
    unfold sp
    rw [← mul_assoc, Nat.cast_pow, ← pow_add]
    exact mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hL1 (by omega)) (by unfold eta; positivity)
  -- the distance
  have hd : dist (S.ef x) (cubeC (S := TT) hM hR (q := q)) ≤ (((4 : ℕ) : ℝ) + 1) * sM (TT) q.1 := hx
  have hxz : S.ef x = levelPoint S n z := hxe.trans hz.symm
  rw [hxz] at hd
  show dist (S.ef (SFCov.ups (hS S) S.mT S.k n (z + unit _ μ))) (cubeC (S := TT) hM hR (q := q)) ≤
    (((9 : ℕ) : ℝ) + 1) * sM (TT) q.1
  have e : S.ef (SFCov.ups (hS S) S.mT S.k n (z + unit _ μ)) = levelPoint S n (z + unit _ μ) := levelPoint_ups S hn.le _
  rw [e]
  have h3 := CoreLean.RetainedUnit.dist_levelPoint_succ S hn.le z μ
  have h4 := dist_triangle (levelPoint S n (z + unit _ μ)) (levelPoint S n z) (cubeC (S := TT) hM hR (q := q))
  rw [dist_comm (levelPoint S n (z + unit _ μ))] at h4
  have h5 := (Lattices.sp_pos (k := S.k) S.Lpos n).le
  push_cast at hd ⊢
  linarith only [hd, h3, h4, hsp, h5]

/-- **The data on the rows of `Z(σ)` are local**: they read `U` on the bonds of the sets `□^{(9)} ⊂ Y(σ)` of the cubes of
the walks, and `A` at the bonds with both ends in one of these sets. -/
theorem rowsQ_local_cubes (hn : n < S.k) (hlev : ∀ l, 4 * hS S + 4 ≤ nn (hS S) S.mT S.k l)
    {hM : 12 ≤ (TT).L ^ (TT).mM} {hR : 12 * (TT).L ≤ (TT).R}
    {ΩD : Set (Tor (ellT (TT).L (TT).mT))} (hD : GridDirichlet (TT) hM hR ΩD) [Fact (S.IsWide ΩD)] (h3L : 3 * S.L ≤ S.L ^ mw)
    (hR8 : 8 ≤ S.R) (hG : G.LieInput) (cset : Finset (Fin 4 × CoarseL (hS S) S.mT S.k n))
    (bset : Finset (Fin 4 × FineL (hS S) S.mT S.k n)) (hcO : ∀ c ∈ cset, c ∈ cO S n) (rM g : ℝ)
    {m : ℕ} {Yc σ : Set (Tor (ellT (TT).L (TT).mT))} (U₁ U₂ : Config N (SequenceAverages.N0 (TT)))
    (hU : ∀ q, (toDomainsDirichlet (TT) hM hR hD).InD q → enl (S := TT) q 9 ⊆ YSigma (S := TT) m n Yc σ →
      ∀ κ x, x ∈ enl (S := TT) q 9 → x + unit _ κ ∈ enl (S := TT) q 9 → U₁ κ x = U₂ κ x)
    (A₁ A₂ : Form1 N (nn (hS S) S.mT S.k n))
    (hA : ∀ q, (toDomainsDirichlet (TT) hM hR hD).InD q → enl (S := TT) q 9 ⊆ YSigma (S := TT) m n Yc σ →
      ∀ μ z, levelPoint S n z ∈ (TT).ef '' enl (S := TT) q 9 →
        levelPoint S n (z + unit _ μ) ∈ (TT).ef '' enl (S := TT) q 9 → A₁ μ z = A₂ μ z)
    (Φ₁ Φ₂ : Quad (TT) N) (h₁ : Φ₁.U = U₁) (h₂ : Φ₂.U = U₂) :
    rowsOf (ZSigma hD m n Yc σ) (rowsQ S n mw hmw' hC hG cset bset rM g Φ₁ A₁) =
      rowsOf (ZSigma hD m n Yc σ) (rowsQ S n mw hmw' hC hG cset bset rM g Φ₂ A₂) := by
  classical
  funext c
  simp only [rowsOf, rowsQ, rowsAll]
  set B₁ := BprimeW cset bset rM (Vq (hS S) S.mT S.k Φ₁.U n) ((g : ℂ) • A₁) with hB₁
  set B₂ := BprimeW cset bset rM (Vq (hS S) S.mT S.k Φ₂.U n) ((g : ℂ) • A₂) with hB₂
  suffices key : ∀ i : retainedLayerBonds (oldSeq S n) Set.univ, i.val = c.val →
      constraintRowL S n B₁ i = constraintRowL S n B₂ i by
    exact congrArg (fun M => ((RetainedSmallField.lieCProj hG M : G.lieCSubmodule hG) : Mat)) (key _ rfl)
  rintro ⟨iv, hiv⟩ hi
  dsimp only at hi
  subst hi
  rw [constraintRowL_apply, constraintRowL_apply]
  split_ifs with hsc
  swap
  · rfl
  refine congrArg (fun M => (((c.val.ac : ℝ) : ℂ))⁻¹ • M) ?_
  rw [hB₁, hB₂]
  -- the bond of the row
  have hcZ : c.val.val.2.1 ∈ ZSigma hD m n Yc σ := c.prop
  by_cases hz : (c.val.val.2.2, crd S n c.val.val.2.1) ∈
      cb (hS S) S.mT S.k n '' (cset : Set (Fin 4 × CoarseL (hS S) S.mT S.k n))
  · obtain ⟨c₀, hc₀m, e⟩ := hz
    have hc₀ : c₀ ∈ cset := Finset.mem_coe.1 hc₀m
    have hlb := lbc_eq_of_row hn ⟨c₀, hcO c₀ hc₀⟩ c.val hsc e
    have hZ : (lbc hn ⟨c₀, hcO c₀ hc₀⟩).val.2.1 ∈ ZSigma (S := TT) hD m n Yc σ := by rw [hlb]; exact hcZ
    obtain ⟨q, hq, h9, hfe⟩ := central_row_cube mw hmw' hC hn hlev h3L (by omega) ⟨c₀, hcO c₀ hc₀⟩ hZ
    have he1 : (cb (hS S) S.mT S.k n c₀).1 = c.val.val.2.2 := congrArg Prod.fst e
    have he2 : (cb (hS S) S.mT S.k n c₀).2 = crd S n c.val.val.2.1 := congrArg Prod.snd e
    rw [← he1, ← he2, h₁, h₂]
    refine Bprime_central_local_Q (TT) hn hlev cset bset rM hc₀ (Q := enl (S := TT) q 9)
      (fun c' hc' hr => ?_) (hU q hq h9)
      (fun μ z hz1 hz2 => by
        show (g : ℂ) • A₁ μ z = (g : ℂ) • A₂ μ z
        rw [hA q hq h9 μ z (levelPoint_mem_of_block (TT) hn.le z hz1)
          (levelPoint_mem_of_block (TT) hn.le _ hz2)])
    exact (box_of_lbc_enl mw hmw' hC hn hlev hD h3L (r := 5) (by omega) hq ⟨c', hcO c' hc'⟩
      (hfe c' (hcO c' hc') hr)).trans (CoreLean.WalkFamilies.enl_mono q (by norm_num))
  · rw [h₁, h₂]
    refine Bprime_not_central_local S cset bset rM _ _ hz ?_
    simp only [Pi.smul_apply]
    congr 1
    have hT : c.val.val.2.1 ∈ S.TL n := by
      have h := c.val.prop.2.1
      have e : c.val.val.1 = n := hsc
      rw [e] at h
      exact h
    obtain ⟨q, hq, h9, x, hx4, hxe⟩ := hcZ
    have hzc := levelPoint_crd S hn.le hT
    have e : (TT).ef (SFCov.ups (hS S) S.mT S.k n (crd S n c.val.val.2.1 + unit _ c.val.val.2.2)) =
        levelPoint S n (crd S n c.val.val.2.1 + unit _ c.val.val.2.2) := levelPoint_ups S hn.le _
    exact hA q hq h9 _ _ ⟨x, CoreLean.WalkFamilies.enl_mono q (by norm_num) hx4, hxe.trans hzc.symm⟩
      ⟨_, row_end_mem S n mw hmw' hC hn hD h3L hq c.val hsc _ hzc c.val.val.2.2 hx4 hxe, e⟩

/-- **The data on the rows of `Z(σ)` are local** on `Y(σ)`, in `U` and in `A` at the bonds with both ends in `Y(σ)`. -/
theorem rowsQ_local (hn : n < S.k) (hlev : ∀ l, 4 * hS S + 4 ≤ nn (hS S) S.mT S.k l)
    {hM : 12 ≤ (TT).L ^ (TT).mM} {hR : 12 * (TT).L ≤ (TT).R}
    {ΩD : Set (Tor (ellT (TT).L (TT).mT))} (hD : GridDirichlet (TT) hM hR ΩD) [Fact (S.IsWide ΩD)] (h3L : 3 * S.L ≤ S.L ^ mw)
    (hR8 : 8 ≤ S.R) (hG : G.LieInput) (cset : Finset (Fin 4 × CoarseL (hS S) S.mT S.k n))
    (bset : Finset (Fin 4 × FineL (hS S) S.mT S.k n)) (hcO : ∀ c ∈ cset, c ∈ cO S n) (rM g : ℝ)
    {m : ℕ} {Yc σ : Set (Tor (ellT (TT).L (TT).mT))} (U₁ U₂ : Config N (SequenceAverages.N0 (TT)))
    (hU : ∀ κ x, x ∈ YSigma (S := TT) m n Yc σ → x + unit _ κ ∈ YSigma (S := TT) m n Yc σ → U₁ κ x = U₂ κ x)
    (A₁ A₂ : Form1 N (nn (hS S) S.mT S.k n))
    (hA : ∀ μ z, levelPoint S n z ∈ Yc ∪ ⋃ c ∈ σ, cell (piSide (S := TT) m n) c →
      levelPoint S n (z + unit _ μ) ∈ Yc ∪ ⋃ c ∈ σ, cell (piSide (S := TT) m n) c → A₁ μ z = A₂ μ z)
    (Φ₁ Φ₂ : Quad (TT) N) (h₁ : Φ₁.U = U₁) (h₂ : Φ₂.U = U₂) :
    rowsOf (ZSigma hD m n Yc σ) (rowsQ S n mw hmw' hC hG cset bset rM g Φ₁ A₁) =
      rowsOf (ZSigma hD m n Yc σ) (rowsQ S n mw hmw' hC hG cset bset rM g Φ₂ A₂) :=
  rowsQ_local_cubes S n mw hmw' hC hn hlev hD h3L hR8 hG cset bset hcO rM g U₁ U₂
    (fun _ _ h9 κ x hx hx' => hU κ x (h9 hx) (h9 hx')) A₁ A₂
    (fun _ _ h9 μ z ⟨_, hx, hxe⟩ ⟨_, hx', hxe'⟩ => hA μ z (hxe ▸ h9 hx) (hxe' ▸ h9 hx')) Φ₁ Φ₂ h₁ h₂

end Quad

end RetainedUnit
end CoreLean
