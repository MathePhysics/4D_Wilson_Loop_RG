import CoreLean.RetainedVertexExpansion
import CoreLean.RetainedVertexNormalForm

/-! The local commutator expansions of the physical vertex coefficients. -/

namespace CoreLean.WalkLocal

open Lattices SeqDom SequenceAverages SequenceOperators PairConcrete Complex
open scoped Matrix.Norms.L2Operator

noncomputable section

variable {N : ℕ} [NeZero N] {S : SeqDom}
local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "Fine" => Site (SequenceAverages.N0 S)
local notation "Scalars" => Form0 N (SequenceAverages.N0 S)
local notation "Forms" => Form1 N (SequenceAverages.N0 S)
local notation "TwoForms" => Form2 N (SequenceAverages.N0 S)
local notation "a" => aC S

private theorem vertex_brk_flip (X Y : Mat) : brk X Y = -brk Y X := by unfold brk; abel

private theorem vertex_brk_neg_right (X Y : Mat) : brk X (-Y) = -brk X Y := by
  simpa only [neg_one_smul] using (brk_smul_right (-1 : ℂ) X Y)

variable (V : Config N (SequenceAverages.N0 S)) (K : Form2 N (SequenceAverages.N0 S))
  (ψ : Form0 N (SequenceAverages.N0 S)) (p A : Form1 N (SequenceAverages.N0 S))
  (lam lap : Form0 N (SequenceAverages.N0 S)) (x : Site (SequenceAverages.N0 S))

set_option maxRecDepth 4096 in
set_option maxHeartbeats 5000000 in
/-- The local vector coefficient uses at most sixteen commutators. -/
theorem retained_vertex_mTilde_expanded (i : Fin 4) :
    RetainedVertexExpanded V K ψ p A lam lap x false (mTilde a V K ψ p (landauDivergenceCurrent V K ψ p) lam i x) 16 := by
  rw [retained_vertex_mTilde]
  have hp : RetainedVertexExpanded V K ψ p A lam lap x false (brk (p i x) (lam x)) 1 := by
    simpa only [retainedVertexInput, retainedVertexField, retainedVertexPath_hol_self, Ad_one] using
      RetainedVertexExpanded.ordinary (V := V) (K := K) (ψ := ψ) (p := p)
          (A := A) (lam := lam) (lap := lap) (x := x) (zeroth := false) .vector .gauge i 0 0 0 x x (retainedVertexPath_self x) (retainedVertexPath_self x) rfl
  have hp' : RetainedVertexExpanded V K ψ p A lam lap x false (brk (p i x) (Ad (V i x) (lam (x + unit _ i)))) 1 := by
    simpa only [retainedVertexInput, retainedVertexField, retainedVertexPath_hol_self,
      retainedVertexPath_hol_fw, Ad_one] using
      RetainedVertexExpanded.ordinary (V := V) (K := K) (ψ := ψ) (p := p)
          (A := A) (lam := lam) (lap := lap) (x := x) (zeroth := false) .vector .gauge i 0 0 0 x (x + unit _ i) (retainedVertexPath_self x) (retainedVertexPath_fw x i) rfl
  have hK : RetainedVertexExpanded V K ψ p A lam lap x false ((∑ j, if j ≠ i then
      let y := x - unit _ j
      let W := (V j y)⁻¹
      (2 : ℂ) • brk (Ad W (K j i y)) (Ad W (Dfw a V j lam y)) +
        brk (Ad W (K j i y)) (Dfw a V i lam x) - brk (K j i x) (Dfw a V i lam x) else 0)) 12 := by
    apply RetainedVertexExpanded.sum (n := 3) Finset.univ
    intro j _
    split_ifs
    · let y := x - unit _ j
      let W := (V j y)⁻¹
      have h₁ : RetainedVertexExpanded V K ψ p A lam lap x false (brk (Ad W (K j i y)) (Ad W (Dfw a V j lam y))) 1 := by
        simpa only [retainedVertexInput, retainedVertexField, retainedVertexPath_hol_bw, W, y] using
          RetainedVertexExpanded.ordinary (V := V) (K := K) (ψ := ψ) (p := p)
          (A := A) (lam := lam) (lap := lap) (x := x) (zeroth := false) .tensor .gaugeDiff j i j 0 y y (retainedVertexPath_bw x j) (retainedVertexPath_bw x j) rfl
      have h₂ : RetainedVertexExpanded V K ψ p A lam lap x false (brk (Ad W (K j i y)) (Dfw a V i lam x)) 1 := by
        simpa only [retainedVertexInput, retainedVertexField, retainedVertexPath_hol_bw,
          retainedVertexPath_hol_self, Ad_one, W, y] using
          RetainedVertexExpanded.ordinary (V := V) (K := K) (ψ := ψ) (p := p)
          (A := A) (lam := lam) (lap := lap) (x := x) (zeroth := false) .tensor .gaugeDiff j i i 0 y x (retainedVertexPath_bw x j) (retainedVertexPath_self x) rfl
      have h₃ : RetainedVertexExpanded V K ψ p A lam lap x false (brk (K j i x) (Dfw a V i lam x)) 1 := by
        simpa only [retainedVertexInput, retainedVertexField, retainedVertexPath_hol_self, Ad_one] using
          RetainedVertexExpanded.ordinary (V := V) (K := K) (ψ := ψ) (p := p)
          (A := A) (lam := lam) (lap := lap) (x := x) (zeroth := false) .tensor .gaugeDiff j i i 0 x x (retainedVertexPath_self x) (retainedVertexPath_self x) rfl
      exact ((h₁.smul 2).add h₂).sub h₃
    · exact RetainedVertexExpanded.zero.mono (Nat.zero_le _)
  have hψ : RetainedVertexExpanded V K ψ p A lam lap x false (brk (Ad (V i x) (ψ (x + unit _ i))) (Dfw a V i lam x)) 1 := by
    simpa only [retainedVertexInput, retainedVertexField, retainedVertexPath_hol_fw,
      retainedVertexPath_hol_self, Ad_one] using
      RetainedVertexExpanded.ordinary (V := V) (K := K) (ψ := ψ) (p := p)
          (A := A) (lam := lam) (lap := lap) (x := x) (zeroth := false) .potential .gaugeDiff 0 0 i 0 (x + unit _ i) x (retainedVertexPath_fw x i) (retainedVertexPath_self x) rfl
  have hψ' : RetainedVertexExpanded V K ψ p A lam lap x false (brk (ψ x) (Dfw a V i lam x)) 1 := by
    simpa only [retainedVertexInput, retainedVertexField, retainedVertexPath_hol_self, Ad_one] using
      RetainedVertexExpanded.ordinary (V := V) (K := K) (ψ := ψ) (p := p)
          (A := A) (lam := lam) (lap := lap) (x := x) (zeroth := false) .potential .gaugeDiff 0 0 i 0 x x (retainedVertexPath_self x) (retainedVertexPath_self x) rfl
  exact ((((hp.add hp').add hK).sub hψ).sub hψ').smul I

set_option maxRecDepth 4096 in
set_option maxHeartbeats 6000000 in
/-- Each gradient coefficient uses at most twenty-four commutators. -/
theorem retained_vertex_k_expanded (i : Fin 4) : RetainedVertexExpanded V K ψ p A lam lap x false (kV a V A lam K ψ p i x) 24 := by
  unfold kV
  rw [retained_vertex_kK1, retained_vertex_kK2, retained_vertex_kpsi]
  have hK₁ : RetainedVertexExpanded V K ψ p A lam lap x false ((∑ j, if i ≠ j then
      brk (Ad (V i x) (Xv a V A lam j (x + unit _ i))) (K i j x) else 0)) 8 := by
    apply RetainedVertexExpanded.sum (n := 2) Finset.univ
    intro j _
    split_ifs
    · let z := x + unit _ i
      have hc : RetainedVertexExpanded V K ψ p A lam lap x false (brk (K i j x) (Ad (V i x) (A j z))) 1 := by
        simpa only [retainedVertexInput, retainedVertexField, retainedVertexPath_hol_fw,
          retainedVertexPath_hol_self, Ad_one] using
          RetainedVertexExpanded.ordinary (V := V) (K := K) (ψ := ψ) (p := p)
          (A := A) (lam := lam) (lap := lap) (x := x) (zeroth := false) .tensor .field i j j 0 x z (retainedVertexPath_self x) (retainedVertexPath_fw x i) rfl
      have hd : RetainedVertexExpanded V K ψ p A lam lap x false (brk (K i j x) (Ad (V i x) (Dfw a V j lam z))) 1 := by
        simpa only [retainedVertexInput, retainedVertexField, retainedVertexPath_hol_fw,
          retainedVertexPath_hol_self, Ad_one] using
          RetainedVertexExpanded.ordinary (V := V) (K := K) (ψ := ψ) (p := p)
          (A := A) (lam := lam) (lap := lap) (x := x) (zeroth := false) .tensor .gaugeDiff i j j 0 x z (retainedVertexPath_self x) (retainedVertexPath_fw x i) rfl
      rw [vertex_brk_flip]
      simp only [Xv, Ad_sub, Ad_smul, brk_sub_right, brk_smul_right]
      simpa only [neg_one_smul] using ((hc.smul (2 * I)).sub (hd.smul I)).smul (-1)
    · exact RetainedVertexExpanded.zero.mono (Nat.zero_le _)
  have hK₂ : RetainedVertexExpanded V K ψ p A lam lap x false ((∑ j, if j ≠ i then
      let y := x - unit _ j
      let W := (V j y)⁻¹
      I • (brk (A i x) (Ad W (K j i y)) +
        brk (Ad W (Dfw a V j lam y)) (Ad W (K j i y)) - brk (A i x) (K j i x)) else 0)) 12 := by
    apply RetainedVertexExpanded.sum (n := 3) Finset.univ
    intro j _
    split_ifs
    · let y := x - unit _ j
      let W := (V j y)⁻¹
      have h₁ : RetainedVertexExpanded V K ψ p A lam lap x false (brk (Ad W (K j i y)) (A i x)) 1 := by
        simpa only [retainedVertexInput, retainedVertexField, retainedVertexPath_hol_bw,
          retainedVertexPath_hol_self, Ad_one, W, y] using
          RetainedVertexExpanded.ordinary (V := V) (K := K) (ψ := ψ) (p := p)
          (A := A) (lam := lam) (lap := lap) (x := x) (zeroth := false) .tensor .field j i i 0 y x (retainedVertexPath_bw x j) (retainedVertexPath_self x) rfl
      have h₂ : RetainedVertexExpanded V K ψ p A lam lap x false (brk (Ad W (K j i y)) (Ad W (Dfw a V j lam y))) 1 := by
        simpa only [retainedVertexInput, retainedVertexField, retainedVertexPath_hol_bw, W, y] using
          RetainedVertexExpanded.ordinary (V := V) (K := K) (ψ := ψ) (p := p)
          (A := A) (lam := lam) (lap := lap) (x := x) (zeroth := false) .tensor .gaugeDiff j i j 0 y y (retainedVertexPath_bw x j) (retainedVertexPath_bw x j) rfl
      have h₃ : RetainedVertexExpanded V K ψ p A lam lap x false (brk (K j i x) (A i x)) 1 := by
        simpa only [retainedVertexInput, retainedVertexField, retainedVertexPath_hol_self, Ad_one] using
          RetainedVertexExpanded.ordinary (V := V) (K := K) (ψ := ψ) (p := p)
          (A := A) (lam := lam) (lap := lap) (x := x) (zeroth := false) .tensor .field j i i 0 x x (retainedVertexPath_self x) (retainedVertexPath_self x) rfl
      dsimp only
      rw [vertex_brk_flip (A i x) (Ad W (K j i y)), vertex_brk_flip (Ad W (Dfw a V j lam y)),
        vertex_brk_flip (A i x) (K j i x)]
      simpa only [neg_one_smul] using
        ((((h₁.smul (-1)).add (h₂.smul (-1))).sub (h₃.smul (-1))).smul I)
    · exact RetainedVertexExpanded.zero.mono (Nat.zero_le _)
  have hψ : RetainedVertexExpanded V K ψ p A lam lap x false (brk (ψ x) (A i x)) 1 := by
    simpa only [retainedVertexInput, retainedVertexField, retainedVertexPath_hol_self, Ad_one] using
      RetainedVertexExpanded.ordinary (V := V) (K := K) (ψ := ψ) (p := p)
          (A := A) (lam := lam) (lap := lap) (x := x) (zeroth := false) .potential .field 0 0 i 0 x x (retainedVertexPath_self x) (retainedVertexPath_self x) rfl
  have hψ' : RetainedVertexExpanded V K ψ p A lam lap x false (brk (Ad (V i x) (ψ (x + unit _ i))) (A i x)) 1 := by
    simpa only [retainedVertexInput, retainedVertexField, retainedVertexPath_hol_fw,
      retainedVertexPath_hol_self, Ad_one] using
      RetainedVertexExpanded.ordinary (V := V) (K := K) (ψ := ψ) (p := p)
          (A := A) (lam := lam) (lap := lap) (x := x) (zeroth := false) .potential .field 0 0 i 0 (x + unit _ i) x (retainedVertexPath_fw x i) (retainedVertexPath_self x) rfl
  have hp : RetainedVertexExpanded V K ψ p A lam lap x false (brk (p i x) (a • A i x)) 1 := by
    simpa only [retainedVertexInput, retainedVertexField, retainedVertexPath_hol_self, Ad_one] using
      RetainedVertexExpanded.ordinary (V := V) (K := K) (ψ := ψ) (p := p)
          (A := A) (lam := lam) (lap := lap) (x := x) (zeroth := false) .vector .scaledField i 0 i 0 x x (retainedVertexPath_self x) (retainedVertexPath_self x) rfl
  have hp' : RetainedVertexExpanded V K ψ p A lam lap x false (brk (p i x) (lam x)) 1 := by
    simpa only [retainedVertexInput, retainedVertexField, retainedVertexPath_hol_self, Ad_one] using
      RetainedVertexExpanded.ordinary (V := V) (K := K) (ψ := ψ) (p := p)
          (A := A) (lam := lam) (lap := lap) (x := x) (zeroth := false) .vector .gauge i 0 0 0 x x (retainedVertexPath_self x) (retainedVertexPath_self x) rfl
  rw [vertex_brk_flip (Yv a A lam i x)]
  simp only [Yv, mul_smul, brk_add_right, brk_smul_right]
  have hp'' := ((hp.smul I).add (hp'.smul I)).smul (-1)
  simpa only [neg_one_smul, brk_smul_right] using ((hK₁.add hK₂).add ((hψ.add hψ').smul I)).add hp''

set_option maxRecDepth 4096 in
private theorem retainedVertex_forwardCurvature_expanded (i j : Fin 4) :
    RetainedVertexExpanded V K ψ p A lam lap x true ((1 / 2 : ℂ) • brk (-I • D1 a V (D0 a V lam) i j x) (K i j x)) 2 := by
  let z := x + unit _ i + unit _ j
  let P := retainedVertexPath_fw_fw x i j
  let Q := retainedVertexPath_fw_fw_swap x i j
  have hP : V.hol P.bonds = V i x * V j (x + unit _ i) := by
    simp [P, retainedVertexPath_fw_fw, Config.hol, Config.val]
  have hQ : V.hol Q.bonds = V j x * V i (x + unit _ j) := by
    simp [Q, retainedVertexPath_fw_fw_swap, Config.hol, Config.val]
  have hHol : plaq V i j x * (V j x * V i (x + unit _ j)) = V i x * V j (x + unit _ i) := by
    rw [plaq_eq]
    group
  have hD : D1 a V (D0 a V lam) i j x =
      (a^2)⁻¹ • (Ad (V.hol P.bonds) (lam z) - Ad (V.hol Q.bonds) (lam z)) := by
    rw [D1_D0, ← Ad_mul, hHol, hP, hQ]
  rw [hD, brk_smul_left, brk_smul_left, vertex_brk_flip _ (K i j x)]
  have h := RetainedVertexExpanded.single
    (RetainedVertexTerm.forwardCurvature (V := V) (K := K) (ψ := ψ) (p := p) (A := A)
      (lam := lam) (lap := lap) i j z P Q rfl rfl rfl (I / 2))
  convert h using 1
  module

set_option maxRecDepth 4096 in
private theorem retainedVertex_transposeCurvature_expanded (i j : Fin 4) :
    RetainedVertexExpanded V K ψ p A lam lap x true ((1 / 2 : ℂ) • kappaT a V i j (fun z => brk (I • lam z) (K i j z)) x) 2 := by
  let z := x - unit _ i - unit _ j
  let P := retainedVertexPath_bw_bw x i j
  let Q := retainedVertexPath_bw_bw_swap x i j
  have hzi : z + unit _ i = x - unit _ j := by dsimp only [z]; abel
  have hzj : z + unit _ j = x - unit _ i := by dsimp only [z]; abel
  have hzi' : x - unit _ j - unit _ i = z := by dsimp only [z]; abel
  have hP : V.hol P.bonds = (V j z * V i (z + unit _ j))⁻¹ := by
    simp [P, retainedVertexPath_bw_bw, Config.hol, Config.val, z, hzj, _root_.mul_inv_rev]
  have hQ : V.hol Q.bonds = (V i z * V j (z + unit _ i))⁻¹ := by
    simp only [Q, retainedVertexPath_bw_bw_swap, Config.hol, Config.val, List.map_cons, List.map_nil,
      List.prod_cons, List.prod_nil, mul_one, Bool.false_eq_true, ite_false, _root_.mul_inv_rev, hzi, hzi']
  have hHol : (V j z * V i (z + unit _ j))⁻¹ * (plaq V i j z)⁻¹ =
      (V i z * V j (z + unit _ i))⁻¹ := by
    rw [← _root_.mul_inv_rev, plaq_eq]
    group
  have hκ : kappaT a V i j (fun w => brk (I • lam w) (K i j w)) x =
      (a ^ 2)⁻¹ • (Ad (V.hol Q.bonds) (brk (I • lam z) (K i j z)) -
        Ad (V.hol P.bonds) (brk (I • lam z) (K i j z))) := by
    change (a ^ 2)⁻¹ • Ad (V j z * V i (z + unit _ j))⁻¹
      (Ad (plaq V i j z)⁻¹ (brk (I • lam z) (K i j z)) - brk (I • lam z) (K i j z)) = _
    rw [Ad_sub, ← Ad_mul, hHol, hP, hQ]
  rw [hκ, brk_smul_left, vertex_brk_flip (lam z)]
  simp only [Ad_smul, Ad_neg]
  have h := RetainedVertexExpanded.single
    (RetainedVertexTerm.transposeCurvature (V := V) (K := K) (ψ := ψ) (p := p) (A := A)
      (lam := lam) (lap := lap) i j z P Q rfl rfl rfl (I / 2))
  convert h using 1
  module

set_option maxRecDepth 4096 in
set_option maxHeartbeats 7400000 in
/-- The zeroth coefficient uses at most ninety-three commutators. -/
theorem retained_vertex_kzero_expanded : RetainedVertexExpanded V K ψ p A lam lap x true (retainedVertexKzero V K ψ p A lam lap x) 93 := by
  have hK : RetainedVertexExpanded V K ψ p A lam lap x true (k0K a V A lam K x) 80 := by
    unfold k0K
    apply RetainedVertexExpanded.sum (n := 20) Finset.univ
    intro i _
    apply RetainedVertexExpanded.sum (n := 5) Finset.univ
    intro j _
    split_ifs
    · have h : RetainedVertexExpanded V K ψ p A lam lap x true (brk (K i j x) (Dfw a V i (A j) x)) 1 := by
        simpa only [retainedVertexInput, retainedVertexField, retainedVertexPath_hol_self, Ad_one] using
          RetainedVertexExpanded.ordinary (V := V) (K := K) (ψ := ψ) (p := p)
          (A := A) (lam := lam) (lap := lap) (x := x) (zeroth := true) .tensor .fieldDiff i j i j x x (retainedVertexPath_self x) (retainedVertexPath_self x) rfl
      rw [brk_smul_left, vertex_brk_flip (Dfw a V i (A j) x), smul_neg]
      simpa only [neg_one_smul] using ((((h.smul (2 * I)).smul (-1)).add
        (retainedVertex_forwardCurvature_expanded V K ψ p A lam lap x i j)).add
        (retainedVertex_transposeCurvature_expanded V K ψ p A lam lap x i j))
    · exact RetainedVertexExpanded.zero.mono (Nat.zero_le _)
  have hdiv : RetainedVertexExpanded V K ψ p A lam lap x true (brk (ψ x) (Ds1L a V A x)) 4 := by
    change RetainedVertexExpanded V K ψ p A lam lap x true (brk (ψ x) (∑ i, Dbw a V i (A i) x)) 4
    rw [show brk (ψ x) (∑ i, Dbw a V i (A i) x) = ∑ i, brk (ψ x) (Dbw a V i (A i) x) by
      simp only [brk, Finset.mul_sum, Finset.sum_mul, Finset.sum_sub_distrib]]
    apply RetainedVertexExpanded.sum (n := 1) Finset.univ
    intro i _
    let y := x - unit _ i
    have h : RetainedVertexExpanded V K ψ p A lam lap x true (brk (ψ x) (Ad (V i y)⁻¹ (Dfw a V i (A i) y))) 1 := by
      simpa only [retainedVertexInput, retainedVertexField, retainedVertexPath_hol_self,
        retainedVertexPath_hol_bw, Ad_one] using
        RetainedVertexExpanded.ordinary (V := V) (K := K) (ψ := ψ) (p := p)
          (A := A) (lam := lam) (lap := lap) (x := x) (zeroth := true) .potential .fieldDiff 0 0 i i x y (retainedVertexPath_self x) (retainedVertexPath_bw x i) rfl
    rw [Dbw_eq_neg_Ad]
    simpa only [vertex_brk_neg_right, neg_one_smul] using h.smul (-1)
  have hlap : RetainedVertexExpanded V K ψ p A lam lap x true (brk (ψ x) (lap x)) 1 := by
    simpa only [retainedVertexInput, retainedVertexField, retainedVertexPath_hol_self, Ad_one] using
      RetainedVertexExpanded.ordinary (V := V) (K := K) (ψ := ψ) (p := p)
          (A := A) (lam := lam) (lap := lap) (x := x) (zeroth := true) .potential .remainder 0 0 0 0 x x (retainedVertexPath_self x) (retainedVertexPath_self x) rfl
  have hψ : RetainedVertexExpanded V K ψ p A lam lap x true (brk ((2 * I) • Ds1L a V A x - I • lap x) (ψ x)) 5 := by
    rw [vertex_brk_flip, brk_sub_right, brk_smul_right, brk_smul_right]
    simpa only [neg_one_smul] using ((hdiv.smul (2 * I)).sub (hlap.smul I)).smul (-1)
  have hp : RetainedVertexExpanded V K ψ p A lam lap x true ((∑ i, brk (Xv a V A lam i x) (p i x))) 8 := by
    apply RetainedVertexExpanded.sum (n := 2) Finset.univ
    intro i _
    have hA : RetainedVertexExpanded V K ψ p A lam lap x true (brk (p i x) (A i x)) 1 := by
      simpa only [retainedVertexInput, retainedVertexField, retainedVertexPath_hol_self, Ad_one] using
        RetainedVertexExpanded.ordinary (V := V) (K := K) (ψ := ψ) (p := p)
          (A := A) (lam := lam) (lap := lap) (x := x) (zeroth := true) .vector .field i 0 i 0 x x (retainedVertexPath_self x) (retainedVertexPath_self x) rfl
    have hD : RetainedVertexExpanded V K ψ p A lam lap x true (brk (p i x) (Dfw a V i lam x)) 1 := by
      simpa only [retainedVertexInput, retainedVertexField, retainedVertexPath_hol_self, Ad_one] using
        RetainedVertexExpanded.ordinary (V := V) (K := K) (ψ := ψ) (p := p)
          (A := A) (lam := lam) (lap := lap) (x := x) (zeroth := true) .vector .gaugeDiff i 0 i 0 x x (retainedVertexPath_self x) (retainedVertexPath_self x) rfl
    rw [vertex_brk_flip]
    simp only [Xv, brk_sub_right, brk_smul_right]
    simpa only [neg_one_smul] using ((hA.smul (2 * I)).sub (hD.smul I)).smul (-1)
  exact (hK.add hψ).add hp

end

end CoreLean.WalkLocal
