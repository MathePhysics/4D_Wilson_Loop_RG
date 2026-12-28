module

public import CoreLean.GridU17
public import CoreLean.SecondEntry25
public import CoreLean.StepActBound

@[expose] public section

/-! # Conjugation and holomorphy of the operators with parameters at a step

* `mixW`: the coordinates of the quadruples `q_t` of `lem:space-admissible`, `q_1 = q`, `q_{-1} = q̄` (`pt_conj`);
* `realD_conj`, `mop_conj`: the matrix of the real version at `q̄` is the conjugate of its matrix at `q`;
* `holoΓ`, `holoT`: the entries of the matrices of `Γ(s)`, `T(s)` are holomorphic in `(s, q)` jointly, for `|s| < e^κ` and
  `q` with `𝔤^c`-valued entries over a fixed gauge field, admissible on `W^-`. -/

open Set
open scoped Classical Matrix Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean
namespace WalkFamilies

open Lattices SeqDom SequenceAverages SequenceIndex WalkBridge WalkLocal PartitionUnity MultiscaleAverages
  RetainedGauge RetainedUnit SequenceOperators CompressedInverse ConcretePairing RetainedSmallField ComplexGauss
  ConjAlgebra

variable {N : ℕ} [NeZero N]

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ

/-! ### The quadruples `q_t` -/

section Mix

variable {G : GaugeGroup N} (hG : G.LieInput) {T : SeqDom}

/-- The quadruple over the gauge field `U` with the coordinates `w = (A', K, ψ, p)`. -/
def pt (U : Config N (SequenceAverages.N0 T)) (w : QuadCoord hG (S := T)) : Quad T N := Quad.move U (liftQ hG w)

/-- The adjoint of the coordinates. -/
def stW (w : QuadCoord hG (S := T)) : QuadCoord hG (S := T) := projQC hG (starQ (liftQ hG w))

/-- **The coordinates of `q_t`**: `w_R + itw_I` with `w_R = ½(w + w^*)`, `w_I = (1/2i)(w - w^*)`. -/
def mixW (t : ℂ) (w : QuadCoord hG (S := T)) : QuadCoord hG (S := T) :=
  (1 / 2 : ℂ) • (w + stW hG w) + (t / 2) • (w - stW hG w)

lemma mixW_one (w : QuadCoord hG (S := T)) : mixW hG 1 w = w := by
  rw [mixW, ← smul_add, add_add_sub_cancel, ← two_smul ℂ w, smul_smul]
  norm_num

lemma mixW_neg_one (w : QuadCoord hG (S := T)) : mixW hG (-1) w = stW hG w := by
  unfold mixW
  module

/-- **`q̄_1 = q_{-1}`** over a gauge field. -/
lemma pt_conj {U : Config N (SequenceAverages.N0 T)} (hU : ∀ μ x, U μ x ∈ G.carrier) (w : QuadCoord hG (S := T)) :
    (pt hG U w).conj = pt hG U (stW hG w) := by
  have h : liftQ hG (stW hG w) = starQ (liftQ hG w) := liftQ_projQ hG (lieCQuad_starQ (lieCQuad_liftQ hG w))
  unfold pt
  rw [h, conj_move, conjCfg_of_gauge hU]

end Mix

/-! ### The real versions at the conjugate quadruple -/

section Conj

variable {G : GaugeGroup N} {T : SeqDom} {I : Type*}
  (K : I → Quad T N → (LBond T → Matrix (Fin N) (Fin N) ℂ) →L[ℂ] (LBond T → Matrix (Fin N) (Fin N) ℂ))

/-- **`𝒦^♯(q̄)` is the conjugate of `𝒦^♯(q)`.** -/
lemma realD_conj (hG : G.LieInput) (ι : I) (Φ : Quad T N) :
    realD K hG ι Φ.conj = conjOp (dataConj hG T) (dataConj hG T) (realD K hG ι Φ) := by
  ext1 f
  funext c
  show _ = (realD K hG ι Φ (fun c' => (f c')ᴴ) c)ᴴ
  rw [realD_apply, realD_apply, Quad.conj_conj, Matrix.conjTranspose_smul, Matrix.conjTranspose_add,
    Matrix.conjTranspose_conjTranspose, add_comm]
  simp only [Matrix.conjTranspose_conjTranspose]
  congr 1
  simp

lemma cvec_conj (hG : G.LieInput) {R : Set (LBond T)} (z : Cix hG R → ℂ) (c : LBond T) :
    cvec hG R (fun j => starRingEnd ℂ (z j)) c = (cvec hG R z c)ᴴ := by
  by_cases hc : c ∈ R
  · rw [cvec_of_mem hG _ ⟨c, hc⟩, cvec_of_mem hG _ ⟨c, hc⟩, Matrix.conjTranspose_sum]
    exact Finset.sum_congr rfl fun a _ => by rw [Matrix.conjTranspose_smul, eb_herm]; rfl
  · rw [cvec_of_notMem hG _ hc, cvec_of_notMem hG _ hc, Matrix.conjTranspose_zero]

/-- **The matrix of the conjugate operator is the conjugate matrix.** -/
lemma mop_conj (hG : G.LieInput) (R' R : Set (LBond T)) (B : (LBond T → Mat) →L[ℂ] (LBond T → Mat)) :
    mop hG R' R (conjOp (dataConj hG T) (dataConj hG T) B) = conjM (mop hG R' R B) := by
  refine Matrix.toLin'.injective (LinearMap.ext fun z => funext fun i => ?_)
  rw [Matrix.toLin'_apply, Matrix.toLin'_apply, mop_mulVec, conjM_mulVec, mop_mulVec]
  have e : cvec hG R (fun j => starRingEnd ℂ (z j)) = fun c => (cvec hG R z c)ᴴ := funext (cvec_conj hG z)
  rw [e]
  show ntr (eb hG i.2 * (B (fun c => (cvec hG R z c)ᴴ) i.1.1)ᴴ) = starRingEnd ℂ (ntr (eb hG i.2 * _))
  rw [← ntr_conjTranspose, Matrix.conjTranspose_mul, eb_herm, ntr_mul_comm]

end Conj

/-! ### The holomorphy -/

set_option hygiene false in
local notation "TT" => walkSeq S n mw hmw hC

namespace ActStep

variable {G : GaugeGroup N} {hG : G.LieInput} {rM : ℝ} {F : ActNums} {S : SeqDom} {n : ℕ} {hj : n + 1 ≤ S.k}
  {mw : ℕ} {hmw : mw ≤ (oldSeq S n).mM} {hC : RetainedBaseCells (oldSeq S n) mw} {γ CD : ℝ}
  {ΩD : Set (Tor (ellT S.L S.mT))} [Fact (S.IsWide ΩD)] (A : ActStep hG rM F hj hmw hC ΩD γ CD) {Sb : Set (Fin 4 × Site (nn (hS S) S.mT S.k n))}

/-- The parameters of the cubes of `W ∖ Z'_0`, extended by zero. -/
def ext0 (_ : ActStep hG rM F hj hmw hC ΩD γ CD) (Z : Finset (scaleGrid S n).Idx) (W : Finset (scaleGrid S (n + 1)).Idx)
    (s : (scaleGrid S (n + 1)).Idx → ℂ) : (scaleGrid S (n + 1)).Idx → ℂ :=
  fun C => if C ∈ W ∧ C ∉ coarseSet S hj Z then s C else 0

/-- The cubes of `W ∖ Z'_0` by their centres. -/
def σT (_ : ActStep hG rM F hj hmw hC ΩD γ CD) (Z : Finset (scaleGrid S n).Idx) (W : Finset (scaleGrid S (n + 1)).Idx) :
    Finset (Tor (ellT S.L S.mT)) := (W \ coarseSet S hj Z).image (gctr S (n + 1))

/-- The coordinates of the parameters on the centres. -/
def τT (Z : Finset (scaleGrid S n).Idx) (W : Finset (scaleGrid S (n + 1)).Idx) :
    ((scaleGrid S (n + 1)).Idx → ℂ) →L[ℂ] (A.σT Z W → ℂ) :=
  ContinuousLinearMap.pi fun c => ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : (scaleGrid S (n + 1)).Idx => ℂ)
    (Finset.mem_image.1 c.2).choose

lemma τT_apply (Z : Finset (scaleGrid S n).Idx) (W : Finset (scaleGrid S (n + 1)).Idx)
    (s : (scaleGrid S (n + 1)).Idx → ℂ) (c : A.σT Z W) : ∃ C ∈ W \ coarseSet S hj Z, gctr S (n + 1) C = c.1 ∧
      A.τT Z W s c = s C :=
  ⟨_, (Finset.mem_image.1 c.2).choose_spec.1, (Finset.mem_image.1 c.2).choose_spec.2, rfl⟩

/-- The parameters on the centres are those of the cubes. -/
lemma sTor_ext0 (Z : Finset (scaleGrid S n).Idx) (W : Finset (scaleGrid S (n + 1)).Idx)
    (s : (scaleGrid S (n + 1)).Idx → ℂ) :
    sTor S (n + 1) (A.ext0 Z W s) = extendParam (A.σT Z W) (A.τT Z W s) := by
  funext c
  by_cases hc : c ∈ A.σT Z W
  · obtain ⟨C, hCW, hCc, hCs⟩ := A.τT_apply Z W s ⟨c, hc⟩
    have e : extendParam (A.σT Z W) (A.τT Z W s) c = A.τT Z W s ⟨c, hc⟩ := by simp [extendParam, hc]
    have hC' := Finset.mem_sdiff.1 hCW
    rw [e, hCs, ← show gctr S (n + 1) C = c from hCc, sTor_gctr S hj, ext0, ite_eq_left hC']
  · have e : extendParam (A.σT Z W) (A.τT Z W s) c = 0 := by simp [extendParam, hc]
    rw [e]
    by_cases h : ∃ C, gctr S (n + 1) C = c
    · obtain ⟨C, rfl⟩ := h
      rw [sTor_gctr S hj, ext0, ite_eq_right]
      exact fun hC' => hc (Finset.mem_image_of_mem _ (Finset.mem_sdiff.2 hC'))
    · rw [sTor, dite_eq_right h]

/-- The bound of the parameters of the walks, for parameters given on the centres. -/
theorem cell_le (Z : Finset (scaleGrid S n).Idx) {κ δ : ℝ} (hκ : 0 ≤ κ) (hδ : 0 < δ)
    (hδM : 2 ^ 14 * κ ≤ δ * (S.L : ℝ) ^ S.mM) (s : Tor (ellT S.L S.mT) → ℂ) (hs : ∀ c, ‖s c‖ ≤ Real.exp κ)
    (ω : RWalk A.hD F.RW) (y y' : Site (SequenceAverages.N0 (TT))) :
    ‖cellParam (cellsP (S := TT) A.hmn (gset S (n + 1) (coarseSet S hj Z))) s ω‖ ≤
      Real.exp (16 * κ) * Real.exp (δ / 2 * ω.dist y y') := by
  have hL : 1 ≤ S.L := S.Lpos
  refine paramP_walks (S := TT) A.hD (m := S.mM + 1) (n := n) (show 4 < S.L by have := A.h28; omega) ?_
    (show (if n + 1 ≤ n then S.Ω (n + 1) else ∅) = ∅ by simp) A.hmn (gset S (n + 1) (coarseSet S hj Z))
    s hκ hδ ?_ (fun c _ => hs c) ω y y'
  · exact A.size.trans (Nat.pow_le_pow_right hL (Nat.le_succ _))
  · refine hδM.trans (mul_le_mul_of_nonneg_left ?_ hδ.le)
    exact pow_le_pow_right₀ (by exact_mod_cast hL) (Nat.le_succ _)

/-- The walks whose cubes outside `Z'_0` lie in `W` have their sets in `W^-`. -/
theorem X_sub_of_cells {Z : Finset (scaleGrid S n).Idx} {W : Finset (scaleGrid S (n + 1)).Idx}
    (hW : coarseSet S hj Z ⊆ W) (ω : RWalk A.hD F.RW)
    (h : ∀ c ∈ cellsP (S := TT) A.hmn (gset S (n + 1) (coarseSet S hj Z)) ω, c ∈ A.σT Z W) : ω.X ⊆ A.Zm W := by
  refine A.cf_sub Z hW (s := fun C => if C ∈ W then 1 else 0) (fun C hC => ite_eq_right hC) ω ?_
  refine Finset.prod_ne_zero_iff.2 fun c hc => ?_
  obtain ⟨C, hC, rfl⟩ := Finset.mem_image.1 (h c hc)
  rw [sTor_gctr S hj, ite_eq_left (Finset.mem_sdiff.1 hC).1]
  exact one_ne_zero

/-- An entry of the matrix of an operator. -/
lemma mop_entry {T : SeqDom} (R' R : Set (LBond T)) (B : (LBond T → Mat) →L[ℂ] (LBond T → Mat)) (i : Cix hG R')
    (k : Cix hG R) : mop hG R' R B i k = ntr (eb hG i.2 * B (cvec hG R (Pi.single k 1)) i.1.1) := by
  have h := congrFun (mop_mulVec hG R' R B (Pi.single k 1)) i
  rw [Matrix.mulVec_single_one] at h
  exact h

variable {Z : Finset (scaleGrid S n).Idx} {W : Finset (scaleGrid S (n + 1)).Idx} (hW : coarseSet S hj Z ⊆ W)
  {κ : ℝ} (hκ : 0 ≤ κ) (hκM : 2 ^ 17 * κ ≤ F.δI * (S.L : ℝ) ^ S.mM)
  {U : Config N (SequenceAverages.N0 (TT))} {s₀ : (scaleGrid S (n + 1)).Idx → ℂ} {w₀ : QuadCoord hG (S := TT)}
  (hs : ∀ C ∈ W, C ∉ coarseSet S hj Z → ‖s₀ C‖ < Real.exp κ)
  (hw : Admissible A.hD F.RW (F.dom G γ (T := TT) n (hM := A.hM) (hR := A.hR)) (A.Zm W) (pt hG U w₀))

include hs in
lemma τT_lt (c : A.σT Z W) : ‖A.τT Z W s₀ c‖ < Real.exp κ := by
  obtain ⟨C, hCW, -, hCs⟩ := A.τT_apply Z W s₀ c
  have h := Finset.mem_sdiff.1 hCW
  rw [hCs]; exact hs C h.1 h.2

/-- From the analyticity of the values to that of the entries of the matrix. -/
theorem entry_analytic {I : Type*} {ω : I → RWalk A.hD F.RW}
    {K : I → Quad (TT) N → (LBond (TT) → Matrix (Fin N) (Fin N) ℂ) →L[ℂ] (LBond (TT) → Matrix (Fin N) (Fin N) ℂ)}
    (hsum : ∀ᶠ p in nhds (s₀, w₀), Summable fun ι => A.cf Z (A.ext0 Z W p.1) (ω ι) • K ι (pt hG U p.2))
    (R' R : Set (LBond (TT)))
    (h : ∀ f, AnalyticAt ℂ (fun p : ((scaleGrid S (n + 1)).Idx → ℂ) × QuadCoord hG (S := TT) =>
      ∑' ι, cellParam (cellsP (S := TT) A.hmn (gset S (n + 1) (coarseSet S hj Z)))
        (extendParam (A.σT Z W) (A.τT Z W s₀ + ((A.τT Z W).comp (ContinuousLinearMap.fst ℂ _ _)) p)) (ω ι) •
          K ι (Quad.move U (liftQ hG w₀ + ((liftQ hG).comp (ContinuousLinearMap.snd ℂ _ _)) p)) f) 0)
    (i : Cix hG R') (k : Cix hG R) :
    AnalyticAt ℂ (fun p : ((scaleGrid S (n + 1)).Idx → ℂ) × QuadCoord hG (S := TT) =>
      mop hG R' R (∑' ι, A.cf Z (A.ext0 Z W p.1) (ω ι) • K ι (pt hG U p.2)) i k) (s₀, w₀) := by
  have h1 : AnalyticAt ℂ (fun p : ((scaleGrid S (n + 1)).Idx → ℂ) × QuadCoord hG (S := TT) => p - (s₀, w₀)) (s₀, w₀) :=
    analyticAt_id.sub analyticAt_const
  have h2 := AnalyticAt.comp_of_eq (h (cvec hG R (Pi.single k 1))) h1 (sub_self _)
  have hΛ : ∃ Λ : (LBond (TT) → Mat) →L[ℂ] ℂ, ∀ g, Λ g = ntr (eb hG i.2 * g i.1.1) :=
    ⟨(ntrL (N := N)).comp (((ContinuousLinearMap.mul ℂ Mat) (eb hG i.2)).comp
      (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : LBond (TT) => Mat) i.1.1)), fun _ => rfl⟩
  obtain ⟨Λ, hΛ⟩ := hΛ
  have h3 := AnalyticAt.comp (g := Λ) (Λ.analyticAt _) h2
  refine h3.congr ?_
  filter_upwards [hsum] with p hp
  rw [mop_entry]
  refine (hΛ _).trans ?_
  refine congrArg (fun X => ntr (eb hG i.2 * X)) (congrFun ?_ i.1.1)
  rw [clm_tsum_apply hp]
  refine tsum_congr fun ι => ?_
  have e1 : A.τT Z W s₀ + A.τT Z W (p - (s₀, w₀)).1 = A.τT Z W p.1 :=
    (map_add (A.τT Z W) _ _).symm.trans (congrArg (A.τT Z W) (add_sub_cancel s₀ p.1))
  have e2 : liftQ hG w₀ + liftQ hG (p - (s₀, w₀)).2 = liftQ hG p.2 :=
    (map_add (liftQ hG) _ _).symm.trans (congrArg (liftQ hG) (add_sub_cancel w₀ p.2))
  have e3 : extendParam (A.σT Z W) (A.τT Z W s₀ + ((A.τT Z W).comp (ContinuousLinearMap.fst ℂ _
      (QuadCoord hG (S := TT)))) (p - (s₀, w₀))) = sTor S (n + 1) (A.ext0 Z W p.1) :=
    (congrArg (extendParam (A.σT Z W)) e1).trans (A.sTor_ext0 Z W p.1).symm
  have e4 : Quad.move U (liftQ hG w₀ + ((liftQ hG).comp (ContinuousLinearMap.snd ℂ
      ((scaleGrid S (n + 1)).Idx → ℂ) _)) (p - (s₀, w₀))) = pt hG U p.2 := congrArg (Quad.move U) e2
  exact congrArg₂ (fun (a : Tor (ellT (TT).L (TT).mT) → ℂ) (Ψ : Quad (TT) N) =>
    cellParam (cellsP (S := TT) A.hmn (gset S (n + 1) (coarseSet S hj Z))) a (ω ι) •
      K ι Ψ (cvec hG R (Pi.single k 1))) e3 e4

include hw in
/-- Admissibility on `W^-` is an open condition on the coordinates over a fixed gauge field. -/
theorem adm_open : ∀ᶠ w in nhds w₀, Admissible A.hD F.RW (F.dom G γ (T := TT) n (hM := A.hM) (hR := A.hR)) (A.Zm W)
    (pt hG U w) := by
  have hall : ∀ k : Cube (TT) A.hM A.hR × Fin (F.RW + 1), ∀ᶠ w in nhds w₀,
      (toDomainsDirichlet (TT) A.hM A.hR A.hD).InD k.1 → enl k.1 ((k.2 : ℕ) + 9) ⊆ A.Zm W →
        pt hG U w ∈ F.dom G γ (T := TT) n (hM := A.hM) (hR := A.hR) k.1 (k.2 : ℕ) := fun k => by
    by_cases hk : (toDomainsDirichlet (TT) A.hM A.hR A.hD).InD k.1 ∧ enl k.1 ((k.2 : ℕ) + 9) ⊆ A.Zm W
    · have h0 := A.loc.2 k.1 k.2 U (liftQ hG w₀) (lieCQuad_liftQ hG w₀)
        (hw k.1 k.2 hk.1 (Nat.le_of_lt_succ k.2.2) hk.2)
      filter_upwards [((liftQ hG).continuous.tendsto w₀).eventually h0] with w hw' _ _ using hw' (lieCQuad_liftQ hG w)
    · exact Filter.Eventually.of_forall fun w h1 h2 => absurd ⟨h1, h2⟩ hk
  filter_upwards [Filter.eventually_all.mpr hall] with w hw' q r hq hr hsub
  exact hw' (q, ⟨r, Nat.lt_succ_of_le hr⟩) hq hsub

include hs in
/-- The conditions on the parameters are open. -/
theorem par_open : ∀ᶠ s in nhds s₀, ∀ C, ‖A.ext0 Z W s C‖ ≤ Real.exp κ := by
  refine Filter.eventually_all.mpr fun C => ?_
  by_cases hC' : C ∈ W ∧ C ∉ coarseSet S hj Z
  · have h1 : Filter.Tendsto (fun s : (scaleGrid S (n + 1)).Idx → ℂ => ‖s C‖) (nhds s₀) (nhds ‖s₀ C‖) :=
      ((continuous_apply C).norm).tendsto s₀
    filter_upwards [h1.eventually_lt_const (hs C hC'.1 hC'.2)] with s hs'
    rw [ext0, ite_eq_left hC']; exact hs'.le
  · refine Filter.Eventually.of_forall fun s => ?_
    rw [ext0, ite_eq_right hC', norm_zero]; exact (Real.exp_pos _).le

lemma ext0_zero (s : (scaleGrid S (n + 1)).Idx → ℂ) (C) (hC' : C ∉ W) : A.ext0 Z W s C = 0 :=
  ite_eq_right fun h => hC' h.1

include hW hκ hκM hs hw in
/-- **The entries of `Γ(s)` are holomorphic in `(s, q)`.** -/
theorem holoΓ (hSb : Sb ⊆ bStarO S n) (R' R : Set (LBond (TT))) (i : Cix hG R') (k : Cix hG R) :
    AnalyticAt ℂ (fun p : ((scaleGrid S (n + 1)).Idx → ℂ) × QuadCoord hG (S := TT) =>
      mop hG R' R (A.opΓ Sb Z (A.ext0 Z W p.1) (pt hG U p.2)) i k) (s₀, w₀) := by
  obtain ⟨b, hb⟩ := A.famΓ hSb
  refine A.entry_analytic (ω := A.ωΓ Sb) (K := A.KΓ Sb) ?_ R' R (fun f => ?_) i k
  · have h1 := (continuous_fst.tendsto (s₀, w₀)).eventually (A.par_open hs)
    have h2 := (continuous_snd.tendsto (s₀, w₀)).eventually (A.adm_open hw)
    filter_upwards [h1, h2] with p hp1 hp2
    exact A.summableΓ hW (A.ext0_zero p.1) hκ hκM (fun C _ => hp1 C) hp2 hSb
  · exact cparam_holo _ hb (dataKind_isBlockNorm (N := N) (TT) A.hRM) (dataKind_isBlockNorm (N := N) (TT) A.hRM)
      dataKind_isSeminormKind dataKind_isSeminormKind F.δI_pos A.loc
      (fun s hs' ι y y' => A.cell_le Z hκ F.δI_pos (by linarith only [hκM, hκ]) s hs' _ y y')
      (A.σT Z W) (fun ι h => A.X_sub_of_cells hW _ h) U (A.τT Z W s₀) (liftQ hG w₀) f _ _ (A.τT_lt hs)
      (fun p => lieCQuad_add hG (lieCQuad_liftQ hG _) (lieCQuad_liftQ hG _)) hw

include hW hκ hκM hs hw in
/-- **The entries of `T(s)` are holomorphic in `(s, q)`.** -/
theorem holoT (hSb : Sb ⊆ bStarO S n) (R' R : Set (LBond (TT))) (i : Cix hG R') (k : Cix hG R) :
    AnalyticAt ℂ (fun p : ((scaleGrid S (n + 1)).Idx → ℂ) × QuadCoord hG (S := TT) =>
      mop hG R' R (A.opT Sb Z (A.ext0 Z W p.1) (pt hG U p.2)) i k) (s₀, w₀) := by
  obtain ⟨b, hb⟩ := A.famT hSb
  refine A.entry_analytic (ω := A.ωT Sb) (K := A.KT Sb) ?_ R' R (fun f => ?_) i k
  · have h1 := (continuous_fst.tendsto (s₀, w₀)).eventually (A.par_open hs)
    have h2 := (continuous_snd.tendsto (s₀, w₀)).eventually (A.adm_open hw)
    filter_upwards [h1, h2] with p hp1 hp2
    exact A.summableT hW (A.ext0_zero p.1) hκ hκM (fun C _ => hp1 C) hp2 hSb
  · exact cparam_holo _ hb (dataKind_isBlockNorm (N := N) (TT) A.hRM) (dataKind_isBlockNorm (N := N) (TT) A.hRM)
      dataKind_isSeminormKind dataKind_isSeminormKind (by linarith only [F.δI_pos]) A.loc
      (fun s hs' ι y y' => A.cell_le Z hκ (by linarith only [F.δI_pos]) (by linarith only [hκM]) s hs' _ y y')
      (A.σT Z W) (fun ι h => A.X_sub_of_cells hW _ h) U (A.τT Z W s₀) (liftQ hG w₀) f _ _ (A.τT_lt hs)
      (fun p => lieCQuad_add hG (lieCQuad_liftQ hG _) (lieCQuad_liftQ hG _)) hw

end ActStep

end WalkFamilies
end CoreLean

end
