module

public import CoreLean.UnitFormWalksT
public import CoreLean.UnitFormWalksII

@[expose] public section

/-! # `lem:unit-form-walks` (core l. 10673), on a wide Dirichlet domain `Ω_D`: the proof

`unit_form_walks_T : UnitFormWalksStatementT G hG`. The numbers: `h = (L - 1)/2`; the smallness numbers `c` of the three
one-cube families (`termCU_family`, `termCT_family`, `termKU_family`) and of the setting (`setting_exists`), `c_Γ` their
minimum with `1/256`; `a_w` that of `hQ_of_walkConfig`; the numbers of `lem:block-inverse-walks` at `a_w`; the rate
`δ = θ_Γ/8` of the family of `Y^{-1}`, and `δ_U = δ/4` (`gamma_family`). Then:

(i) `gamma_family` with the one-cube families on `𝔔_Γ` (`𝔔_Γ(□, 0)` small) and the family of `(Y + Σ𝒵)^{-1}` of
`lem:block-inverse-walks`(iv) on `𝔔_Y ⊇ 𝔔_Γ`; the setting exists at the admissible pairs (`setting_exists`), `Q` maps
the compressed forms to `𝔤^c` there (`hQ_of_walkConfig`), and the entries are (W1) at `y = c₋` (`entry_le_of_family`).

(ii) `unitF_*` with `Y = □̃^{K_Γ}`; the terms outside `I^U_□` are long (`long_dist_ge_le`: their cubes have the radii at
most `R_X` and the indices at most `n` (`index_le_of_InD`), and `11L + 2(R_X + 10) ≤ K_Γ`), and the truncation is
`trunc_entry_le_gen` with `entry_diff_trunc` (the restriction `1_S` fixes `δ_{c'}Z` for `c' ∈ S_□`). -/

open scoped Matrix.Norms.L2Operator
open Filter Topology

noncomputable section

namespace CoreLean
namespace WalkFamilies

open Lattices SeqDom SequenceAverages SequenceIndex WalkLocal SFBounds BlockFormDirichlet WalkBridge PartitionUnity
  SequenceOperators CompressedInverse RetainedUnit ConcretePairing MultiscaleAverages RetainedGauge

variable {N : ℕ} [NeZero N]

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "GLN" => (Matrix (Fin N) (Fin N) ℂ)ˣ

section Generic

variable {E₁ E₂ E₃ E₄ E₅ E₆ : Type*} [NormedAddCommGroup E₁] [NormedSpace ℂ E₁] [NormedAddCommGroup E₂]
  [NormedSpace ℂ E₂] [NormedAddCommGroup E₃] [NormedSpace ℂ E₃] [NormedAddCommGroup E₄] [NormedSpace ℂ E₄]
  [NormedAddCommGroup E₅] [NormedSpace ℂ E₅] [NormedAddCommGroup E₆] [NormedSpace ℂ E₆]

omit [NeZero N] in
/-- `R(RP)Y = (RP)Y` for an idempotent `R`. -/
lemma restr_left_idem (R : E₁ →L[ℂ] E₁) (hR : R.comp R = R) (P : E₂ →L[ℂ] E₁) (Y : E₃ →L[ℂ] E₂) :
    R.comp ((R.comp P).comp Y) = (R.comp P).comp Y := by
  rw [← ContinuousLinearMap.comp_assoc, ← ContinuousLinearMap.comp_assoc, hR]

omit [NeZero N] in
/-- `(P(YR))R = P(YR)` for an idempotent `R`. -/
lemma restr_right_idem (R : E₁ →L[ℂ] E₁) (hR : R.comp R = R) (P : E₂ →L[ℂ] E₃) (Y : E₁ →L[ℂ] E₂) :
    (P.comp (Y.comp R)).comp R = P.comp (Y.comp R) := by
  rw [ContinuousLinearMap.comp_assoc, ContinuousLinearMap.comp_assoc, hR]

omit [NeZero N] in
/-- The products `D_l(A(BC))D_r` depend on the factors only. -/
lemma comp5_congr (Dl : E₂ →L[ℂ] E₁) (Dr : E₆ →L[ℂ] E₅) {A A' : E₃ →L[ℂ] E₂} {B B' : E₄ →L[ℂ] E₃}
    {C C' : E₅ →L[ℂ] E₄} (hA : A = A') (hB : B = B') (hC : C = C') :
    Dl.comp ((A.comp (B.comp C)).comp Dr) = Dl.comp ((A'.comp (B'.comp C')).comp Dr) := by
  rw [hA, hB, hC]

omit [NeZero N] in
/-- `Sum.elim f g m` at two arguments at which `f` and `g` agree. -/
lemma sumElim_congr {α β Q X : Type*} (f : α → Q → X) (g : β → Q → X) (m : α ⊕ β) (Φ Φ' : Q)
    (hf : ∀ a, f a Φ = f a Φ') (hg : ∀ b, g b Φ = g b Φ') : Sum.elim f g m Φ = Sum.elim f g m Φ' := by
  rcases m with a | b
  exacts [hf a, hg b]

omit [NeZero N] in
/-- `P(RP)Y = (RP)Y` for an idempotent `P` commuting with `R`. -/
lemma proj_left_fix (R P : E₁ →L[ℂ] E₁) (hP : P.comp P = P) (hc : P.comp R = R.comp P) (Y : E₃ →L[ℂ] E₁) :
    P.comp ((R.comp P).comp Y) = (R.comp P).comp Y := by
  rw [← ContinuousLinearMap.comp_assoc, ← ContinuousLinearMap.comp_assoc, hc, ContinuousLinearMap.comp_assoc R P P,
    hP]

omit [NeZero N] in
/-- **Products `(RP)((A(BC))R)` with an idempotent `R`**: `R` fixes them on both sides, and they depend on the
argument only through the factors. -/
lemma uf_props_gen {I Q : Type*} (R : E₁ →L[ℂ] E₁) (hR : R.comp R = R) (P : E₂ →L[ℂ] E₁)
    (A : I → Q → E₃ →L[ℂ] E₂) (B : I → Q → E₄ →L[ℂ] E₃) (C : I → Q → E₁ →L[ℂ] E₄) (rel : Q → Q → Prop)
    (hA : ∀ ι Φ Φ', rel Φ Φ' → A ι Φ = A ι Φ') (hB : ∀ ι Φ Φ', rel Φ Φ' → B ι Φ = B ι Φ')
    (hC : ∀ ι Φ Φ', rel Φ Φ' → C ι Φ = C ι Φ') :
    (∀ ι Φ Φ', rel Φ Φ' → (R.comp P).comp (((A ι Φ).comp ((B ι Φ).comp (C ι Φ))).comp R) =
      (R.comp P).comp (((A ι Φ').comp ((B ι Φ').comp (C ι Φ'))).comp R)) ∧
    (∀ ι Φ, R.comp ((R.comp P).comp (((A ι Φ).comp ((B ι Φ).comp (C ι Φ))).comp R)) =
        (R.comp P).comp (((A ι Φ).comp ((B ι Φ).comp (C ι Φ))).comp R) ∧
      ((R.comp P).comp (((A ι Φ).comp ((B ι Φ).comp (C ι Φ))).comp R)).comp R =
        (R.comp P).comp (((A ι Φ).comp ((B ι Φ).comp (C ι Φ))).comp R)) := by
  refine ⟨fun ι Φ Φ' h => ?_, fun ι Φ => ⟨restr_left_idem R hR P _,
    restr_right_idem R hR (R.comp P) ((A ι Φ).comp ((B ι Φ).comp (C ι Φ)))⟩⟩
  rw [hA ι Φ Φ' h, hB ι Φ Φ' h, hC ι Φ Φ' h]

end Generic

/-- `π` is idempotent on the data. -/
lemma projD_comp_self {G : GaugeGroup N} (hG : G.LieInput) (T : SeqDom) :
    (projD hG T).comp (projD hG T) = projD hG T := by
  ext1 f
  exact projD_idem hG T f

open Classical in
/-- `π` commutes with `1_S`. -/
lemma projD_restrS {G : GaugeGroup N} (hG : G.LieInput) (S : SeqDom) {n : ℕ} (mw : ℕ) (hmw : mw ≤ (oldSeq S n).mM)
    (hC : RetainedBaseCells (oldSeq S n) mw) (Sb : Set (Fin 4 × Site (nn (hS S) S.mT S.k n))) :
    (projD hG (walkSeq S n mw hmw hC)).comp (restrS S n Sb) = (restrS S n Sb).comp (projD hG (walkSeq S n mw hmw hC)) := by
  ext1 f
  funext (c : LBond (oldSeq S n))
  have hp0 : piProj hG (0 : Mat) = 0 := by simpa using proj_smul hG 0 (0 : Mat)
  show piProj hG (restrS S n Sb f c) = restrS S n Sb
    (show LBond (oldSeq S n) → Mat from projD hG (walkSeq S n mw hmw hC) f) c
  rw [restrS_apply, restrS_apply]
  split_ifs
  · rfl
  · exact hp0

open Classical in
/-- **The terms `1_Sπ𝒞^T_□𝒦_κ𝒞^U_{□'}1_S`** do not depend on the second entry (if the terms of the inverse family do
not), and `1_S` fixes them on both sides. -/
lemma uf_props {G : GaugeGroup N} (hG : G.LieInput) (S : SeqDom) {n : ℕ} (mw : ℕ) (hmw : mw ≤ (oldSeq S n).mM)
    (hC : RetainedBaseCells (oldSeq S n) mw) {hM : 12 ≤ (walkSeq S n mw hmw hC).L ^ (walkSeq S n mw hmw hC).mM}
    {hR : 12 * (walkSeq S n mw hmw hC).L ≤ (walkSeq S n mw hmw hC).R}
    {ΩD : Set (Tor (ellT (walkSeq S n mw hmw hC).L (walkSeq S n mw hmw hC).mT))} (hD : GridDirichlet (walkSeq S n mw hmw hC) hM hR ΩD) [Fact (S.IsWide ΩD)]
    (Sb : Set (Fin 4 × Site (nn (hS S) S.mT S.k n))) {JI Ig : Type}
    (KI : JI → Quad (walkSeq S n mw hmw hC) N →
      (LBond (walkSeq S n mw hmw hC) → Mat) →L[ℂ] (LBond (walkSeq S n mw hmw hC) → Mat))
    (hindI : ∀ j (Φ Φ' : Quad (walkSeq S n mw hmw hC) N), Φ.U = Φ'.U → KI j Φ = KI j Φ')
    (fT : Ig → DCube hD) (fM : Ig → JI ⊕ DCube hD) (fU : Ig → DCube hD) :
    let K := fun (ι : Ig) (Φ' : Quad (walkSeq S n mw hmw hC) N) =>
        ((restrS S n Sb).comp (projD hG (walkSeq S n mw hmw hC))).comp
          ((((hMul (hsq hD (fT ι).1)).comp (chatT S n (RetainedUnit.Vq (hS S) S.mT S.k Φ'.U n))).comp
            ((Sum.elim (fun (j : JI) (Φ : Quad (walkSeq S n mw hmw hC) N) =>
                ((((sp S.L S.k n) ^ 2 : ℝ) : ℂ) • restrS S n (bO S n)).comp
                  ((KI j Φ).comp ((projD hG (walkSeq S n mw hmw hC)).comp (restrS S n (bO S n)))))
              (fun (q : DCube hD) (Φ : Quad (walkSeq S n mw hmw hC) N) => (hMul (hsq hD q.1)).comp
                (ghat S n (RetainedUnit.Vq (hS S) S.mT S.k Φ.U n) - restrS S n (bO S n))) (fM ι) Φ').comp
              ((hMul (hsq hD (fU ι).1)).comp (chat S n (RetainedUnit.Vq (hS S) S.mT S.k Φ'.U n))))).comp
            (restrS S n Sb))
    (∀ ι (Φ Φ' : Quad (walkSeq S n mw hmw hC) N), Φ.U = Φ'.U → K ι Φ = K ι Φ') ∧
    (∀ ι Φ, (restrS S n Sb).comp (K ι Φ) = K ι Φ ∧ (K ι Φ).comp (restrS S n Sb) = K ι Φ) ∧
    (∀ ι Φ, (projD hG (walkSeq S n mw hmw hC)).comp (K ι Φ) = K ι Φ) := by
  intro K
  -- the three factors, as functions of the index and the pair
  let A := fun (ι : Ig) (Φ : Quad (walkSeq S n mw hmw hC) N) =>
    (hMul (hsq hD (fT ι).1)).comp (chatT S n (RetainedUnit.Vq (hS S) S.mT S.k Φ.U n))
  let fI := fun (j : JI) (Φ : Quad (walkSeq S n mw hmw hC) N) =>
    ((((sp S.L S.k n) ^ 2 : ℝ) : ℂ) • restrS S n (bO S n)).comp
      ((KI j Φ).comp ((projD hG (walkSeq S n mw hmw hC)).comp (restrS S n (bO S n))))
  let gK := fun (q : DCube hD) (Φ : Quad (walkSeq S n mw hmw hC) N) => (hMul (hsq hD q.1)).comp
    (ghat S n (RetainedUnit.Vq (hS S) S.mT S.k Φ.U n) - restrS S n (bO S n))
  let B := fun (ι : Ig) (Φ : Quad (walkSeq S n mw hmw hC) N) => Sum.elim fI gK (fM ι) Φ
  let C := fun (ι : Ig) (Φ : Quad (walkSeq S n mw hmw hC) N) =>
    (hMul (hsq hD (fU ι).1)).comp (chat S n (RetainedUnit.Vq (hS S) S.mT S.k Φ.U n))
  have hA : ∀ ι (Φ Φ' : Quad (walkSeq S n mw hmw hC) N), Φ.U = Φ'.U → A ι Φ = A ι Φ' := fun ι Φ Φ' h =>
    congrArg (fun U => (hMul (hsq hD (fT ι).1)).comp (chatT S n (RetainedUnit.Vq (hS S) S.mT S.k U n))) h
  have hB : ∀ ι (Φ Φ' : Quad (walkSeq S n mw hmw hC) N), Φ.U = Φ'.U → B ι Φ = B ι Φ' := fun ι Φ Φ' h =>
    sumElim_congr fI gK (fM ι) Φ Φ'
      (fun j => congrArg (fun X : (LBond (walkSeq S n mw hmw hC) → Mat) →L[ℂ] (LBond (walkSeq S n mw hmw hC) → Mat) =>
        ((((sp S.L S.k n) ^ 2 : ℝ) : ℂ) • restrS S n (bO S n)).comp
          (X.comp ((projD hG (walkSeq S n mw hmw hC)).comp (restrS S n (bO S n))))) (hindI j Φ Φ' h))
      (fun q => congrArg (fun U => (hMul (hsq hD q.1)).comp
        (ghat S n (RetainedUnit.Vq (hS S) S.mT S.k U n) - restrS S n (bO S n))) h)
  have hC' : ∀ ι (Φ Φ' : Quad (walkSeq S n mw hmw hC) N), Φ.U = Φ'.U → C ι Φ = C ι Φ' := fun ι Φ Φ' h =>
    congrArg (fun U => (hMul (hsq hD (fU ι).1)).comp (chat S n (RetainedUnit.Vq (hS S) S.mT S.k U n))) h
  obtain ⟨h1, h2⟩ := uf_props_gen (restrS S n Sb) (restrS_idem S n Sb) (projD hG (walkSeq S n mw hmw hC)) A B C
    (fun Φ Φ' : Quad (walkSeq S n mw hmw hC) N => Φ.U = Φ'.U) hA hB hC'
  exact ⟨h1, h2, fun ι Φ => proj_left_fix (restrS S n Sb) (projD hG (walkSeq S n mw hmw hC))
    (projD_comp_self hG _) (projD_restrS hG S mw hmw hC Sb) _⟩

open Classical in
/-- **`lem:unit-form-walks`** (core l. 10673), on a wide Dirichlet domain `Ω_D`. -/
theorem unit_form_walks_T {G : GaugeGroup N} (hG : G.LieInput) (hGc : IsClosed G.mats)
    (hconn : IsConnected (G.carrier : Set GLN)) : UnitFormWalksStatementT G hG := by
  intro R₀ hL28 β hβ hβ1 ccube hccube rM hrM
  have hN : 1 ≤ N := Nat.one_le_iff_ne_zero.mpr (NeZero.ne N)
  have hLh : R₀.L = 2 * hS R₀ + 1 := L_eq R₀
  have hh : 1 ≤ hS R₀ := by omega
  have h28 : 28 ≤ 2 * hS R₀ + 1 := by omega
  obtain ⟨cU, CbU, hcU, hCbU, hFU⟩ := termCU_family G hGc hN (hS R₀) hh h28
  obtain ⟨cT, CbT, hcT, hCbT, hFT⟩ := termCT_family G hGc hN (hS R₀) hh h28
  obtain ⟨cK, CbK, hcK, hCbK, hFK⟩ := termKU_family G hGc hN (hS R₀) hh h28
  obtain ⟨cS, hcS, hSet⟩ := setting_exists G hGc hN (hS R₀) hh hrM
  obtain ⟨a, ha, hQa⟩ := hQ_of_walkConfig hG hGc hconn R₀.L R₀.three_le_L
  obtain ⟨m₀, e₀, mw, Mst, cE, γb, δ₀, θΓ, Cent, hcE, hγb, hδ₀, -, hθΓ, -, hCent, hBIW⟩ :=
    block_inverse_walks_T hG hGc hconn R₀ hL28 β hβ hβ1 ccube hccube a ha
  -- the numbers
  have hL0 : (0 : ℝ) < R₀.L := by exact_mod_cast R₀.Lpos
  set δ : ℝ := θΓ / 8 with hδdef
  have hδ : 0 < δ := by positivity
  set E12 : ℝ := Real.exp (δ * (12 * (R₀.L : ℝ) ^ 2)) with hE12
  set BT : ℝ := E12 * (N * (1 + 16 * Lr (hS R₀) ^ 3 * CbT)) with hBT
  set BK : ℝ := E12 * (N * (8 * (Fintype.card (BlockPaths.Pts (hS R₀)) : ℝ) * CbK ^ 2) + 1) with hBK
  set BU : ℝ := E12 * (1 + 2 * Lr (hS R₀) ^ 3 * CbU) with hBU
  set BI : ℝ := 8 * Cent * (1 + (R₀.toContSeq).c1 (1 / 4) (θΓ / 4)) with hBI
  set N2 : ℝ := countN2 R₀.L (200 * R₀.L) with hN2
  set CU : ℝ := (2 + Real.sqrt N) * 1 * ((R₀.toContSeq).c1 (1 / 4) (δ / 2) * N2 * BT *
    ((R₀.toContSeq).c1 (1 / 4) δ * N2 * ((R₀.L : ℝ) ^ 2 * (2 + Real.sqrt N) * BI + BK) * BU)) with hCU
  set cGam : ℝ := min (min cU (min cT cK)) (min cS (1 / 256)) with hcGam
  set Mst' : ℝ := max Mst ((R₀.toContSeq).r1 (1 / 4) (δ / 2)) with hMst'
  have hLr := Lr_pos (hS R₀)
  have hCU0 : 0 ≤ CU := by
    have h1 := c1_pos R₀ (α := 1 / 4) (δ := δ / 2) (by norm_num) (by positivity)
    have h2 := c1_pos R₀ (α := 1 / 4) (δ := δ) (by norm_num) hδ
    have h3 := c1_pos R₀ (α := 1 / 4) (δ := θΓ / 4) (by norm_num) (by positivity)
    have hN20 : 0 ≤ N2 := by rw [hN2]; unfold countN2; positivity
    have hBT0 : 0 ≤ BT := by positivity
    have hBK0 : 0 ≤ BK := by positivity
    have hBU0 : 0 ≤ BU := by positivity
    have hBI0 : 0 ≤ BI := by positivity
    positivity
  have hcGam : 0 < cGam := lt_min (lt_min hcU (lt_min hcT hcK)) (lt_min hcS (by norm_num))
  refine ⟨m₀, e₀, mw, Mst', a, cE, γb, δ₀, θΓ, Cent, cGam, CU, δ / 2 / 2, ha, hcE, hγb, hδ₀, hθΓ, hCent, hcGam,
    hCU0, by positivity, ?_⟩
  intro RX RW S n hSL hn hR12 mw' hmw hC T hM hR e m' hme heM hWS hsep ΩD hD hWD 𝔔u 𝔔 D δY Mw CY J ωY bY KY hCY hY hrad
    hind hexpY hsmallE hsmall Sb hSb E R good goodσ KΓ
  -- the walk setting
  obtain ⟨hTL, h10, he2, hm0, he0, hmwT, h21, hlevT, hRM21, hMstT⟩ := hWS
  have hWS₀ : WalkSetting R₀ m₀ e₀ mw Mst T e m' :=
    ⟨hTL, h10, he2, hm0, he0, hmwT, h21, hlevT, hRM21, (le_max_left _ _).trans hMstT⟩
  have hTS : T.L = S.L := rfl
  have hTm : T.mM = mw' := rfl
  have hSh : hS S = hS R₀ := by
    show (S.L - 1) / 2 = (R₀.L - 1) / 2
    rw [hSL]
  have hTLr : (T.L : ℝ) = R₀.L := by exact_mod_cast hTL
  have hL1 : (1 : ℝ) ≤ T.L := by exact_mod_cast T.Lpos
  have hMw1 : (1 : ℝ) ≤ (T.L : ℝ) ^ T.mM := one_le_pow₀ hL1
  have hRMe : ((T.R * T.L ^ T.mM : ℕ) : ℝ) = (T.R : ℝ) * (T.L : ℝ) ^ T.mM := by push_cast; ring
  have hMwRM : (T.L : ℝ) ^ T.mM ≤ ((T.R * T.L ^ T.mM : ℕ) : ℝ) := by
    rw [hRMe]
    have hR1 : (1 : ℝ) ≤ T.R := by exact_mod_cast T.one_le_R
    have := mul_le_mul_of_nonneg_right hR1 (by positivity : (0 : ℝ) ≤ (T.L : ℝ) ^ T.mM)
    linarith only [this]
  have hRMT : 2 * (T.L : ℝ) ≤ ((T.R * T.L ^ T.mM : ℕ) : ℝ) := by
    have h1 : (T.L : ℝ) * 1 ≤ (T.L : ℝ) * (T.L : ℝ) ^ T.mM :=
      mul_le_mul_of_nonneg_left hMw1 (by positivity)
    linarith only [h1, hRM21, hL1]
  have hRM1 : T.L ≤ T.R * T.L ^ T.mM := L_le_RM hR
  have h20 : 20 * T.L ≤ (20 + 2 * RW) * T.L := Nat.mul_le_mul_right _ (by omega)
  have hRL : 16 * T.L ≤ T.R := by omega
  have hR2 : 2 * S.L ≤ T.R := by omega
  have hR3 : 3 ≤ S.R := by have := S.three_le_L; omega
  have hR4 : 4 ≤ S.R := by have := S.three_le_L; omega
  have h28T : 28 ≤ T.L := hTL ▸ hL28
  have hML : S.L ^ 3 ≤ S.L ^ mw' := Nat.pow_le_pow_right S.Lpos (by omega)
  have hr1 : (T.toContSeq).r1 (1 / 4) δ ≤ ((T.R * T.L ^ T.mM : ℕ) : ℝ) := by
    rw [CoreLean.SFBounds.r1_congr hTL]
    exact ((r1_anti R₀ (by norm_num) (by positivity) (half_le_self hδ.le)).trans (le_max_right _ _)).trans
      (hMstT.trans hMwRM)
  have hr2 : (T.toContSeq).r1 (1 / 4) (δ / 2) ≤ ((T.R * T.L ^ T.mM : ℕ) : ℝ) := by
    rw [CoreLean.SFBounds.r1_congr hTL]
    exact (le_max_right _ _).trans (hMstT.trans hMwRM)
  -- `lem:block-inverse-walks` at the walk sequence
  have hRX : 32 * T.L ≤ RX := by show 32 * T.L ≤ 50 * R₀.L; omega
  have hRXW : RX ≤ RW := by show 50 * R₀.L ≤ 200 * R₀.L; omega
  obtain ⟨hlocY, -, -, hiv⟩ := hBIW T hM hR hme heM hWS₀ RX RW hRX hRXW hsep hD CY ωY bY KY hCY hY hrad hind hexpY
    hsmallE
  obtain ⟨bI, hradI, hindI, hKI, hInvE⟩ := hiv hsmall
  set JI := biIdx hD hRXW ωY with hJIdef
  set ωI := biPW hD hRXW ωY with hωIdef
  set KI := biPK hG hD hRXW γb KY ωY with hKIdef
  -- the local domains `𝔔_Γ`
  have h𝔔loc : IsLocalDomains G 𝔔 := qGam_localDomains hG ((min_le_right _ _).trans (min_le_right _ _)) RX hlocY
  have h𝔔Y : ∀ q r, 𝔔 q r ⊆ QY (hM := hM) (hR := hR) G ccube cE RX q r := qGam_sub_QY G ccube cE RX cGam
  have h𝔔s : ∀ {c : ℝ}, cGam ≤ c → ∀ q, 𝔔 q 0 ⊆ QSmall G c 9 q := fun hc q Φ hΦ =>
    qSmall_mono_c hc (qGam_zero_sub G ccube cE RX cGam q hΦ)
  have hcU' : cGam ≤ cU := (min_le_left _ _).trans (min_le_left _ _)
  have hcT' : cGam ≤ cT := (min_le_left _ _).trans ((min_le_right _ _).trans (min_le_left _ _))
  have hcK' : cGam ≤ cK := (min_le_left _ _).trans ((min_le_right _ _).trans (min_le_right _ _))
  have hcS' : cGam ≤ cS := (min_le_right _ _).trans (min_le_left _ _)
  -- the one-cube families
  let ω1 : DCube hD → RWalk hD RW := fun q => walk1 hD RW q.1 q.2 0 (Nat.zero_le _)
  have hω1 : ∀ q, (ω1 q).cubes = [(q.1, 0)] := fun q => rfl
  have hSLr : (S.L : ℝ) = R₀.L := by exact_mod_cast hSL
  have hFT' := hFT S hSh hn mw' hmw hC hD hlevT hR2 hRMT hML hR3 hRL hRM1 𝔔 (h𝔔s hcT') ω1 hω1 (δ := δ) hδ.le
  have hFK' := hFK S hSh hn mw' hmw hC hD hlevT hR2 hRMT hML hR3 hRL hRM1 𝔔 (h𝔔s hcK') ω1 hω1 (δ := δ) hδ.le
  have hFU' := hFU S hSh hn mw' hmw hC hD hlevT hR2 hRMT hML hR3 hRL hRM1 𝔔 (h𝔔s hcU') ω1 hω1 (δ := δ) hδ.le
  rw [hSLr] at hFT' hFK' hFU'
  -- the family of `(Y + Σ𝒵)^{-1}` on `𝔔_Γ`
  have hKI' := hKI.mono h𝔔Y
  rw [CoreLean.SFBounds.c1_congr hTL] at hKI'
  -- the family of `Γ_S(𝐔, 0)`
  obtain ⟨bg, hcub, hfam, hexpG⟩ := gamma_family hG S hn mw' hmw hC hD h28T hsep hRMT hRM1
    hδ hr1 hr2 (stepIn_walk hmw hC hn hR) Sb hFT' hFK' hFU' hKI'
  let Ig := ProdIdx ω1 (prodW (Sum.elim ωI ω1) ω1)
  let ωg := prodW ω1 (prodW (Sum.elim ωI ω1) ω1)
  let fT := fun ι : Ig => ι.1.1
  let fM := fun ι : Ig => ι.1.2.1.1
  let fU := fun ι : Ig => ι.1.2.1.2
  -- the constant `C_U`
  have hfamU := hfam.mono_const (B' := CU) (le_of_eq (by rw [CoreLean.SFBounds.c1_congr hTL, CoreLean.SFBounds.c1_congr hTL, hTL, hSLr]))
  -- the radii `0` and `R_X`
  have hradg : ∀ ι, ∀ c ∈ (ωg ι).cubes, c.2 = 0 ∨ c.2 = RX := by
    intro ι c hc
    rw [hcub ι] at hc
    rcases List.mem_append.mp hc with hc | hc
    · exact Or.inl (by rw [List.mem_singleton.mp hc])
    · rcases List.mem_append.mp hc with hc | hc
      · rcases hfm : ι.1.2.1.1 with j | q
        · simp only [hfm, Sum.elim_inl] at hc
          exact hradI j c hc
        · simp only [hfm, Sum.elim_inr] at hc
          exact Or.inl (by rw [List.mem_singleton.mp hc])
      · exact Or.inl (by rw [List.mem_singleton.mp hc])
  -- the expansion of `Γ_S(𝐔, 0)` at the pairs of (i)
  have h21T : 21 * T.L ≤ T.R := by omega
  have hexpΓ : ∀ Φ, good Φ → ∀ σ, goodσ Φ σ →
      IsWalkExpansion (fun (ι : Ig) (Φ' : Quad T N) =>
        ((restrS S n Sb).comp (projD hG (walkSeq S n mw' hmw hC))).comp
          ((((hMul (hsq hD (fT ι).1)).comp (chatT S n (RetainedUnit.Vq (hS S) S.mT S.k Φ'.U n))).comp
            ((Sum.elim (fun (j : JI) (Φ : Quad T N) =>
                ((((sp S.L S.k n) ^ 2 : ℝ) : ℂ) • restrS S n (bO S n)).comp
                  ((KI j Φ).comp ((projD hG (walkSeq S n mw' hmw hC)).comp (restrS S n (bO S n)))))
              (fun (q : DCube hD) (Φ : Quad T N) => (hMul (hsq hD q.1)).comp
                (ghat S n (RetainedUnit.Vq (hS S) S.mT S.k Φ.U n) - restrS S n (bO S n))) (fM ι) Φ').comp
              ((hMul (hsq hD (fU ι).1)).comp (chat S n (RetainedUnit.Vq (hS S) S.mT S.k Φ'.U n))))).comp
            (restrS S n Sb))) Φ (GammaS hG S n ΩD Φ.U 0 σ Sb) := by
    intro Φ hgood σ hσ
    obtain ⟨hΦ, hWC⟩ := hgood
    obtain ⟨hV, hcs, hbs⟩ := hσ
    obtain ⟨Inv, i2, iexp⟩ := hInvE Φ (fun q r hq hr hsub => h𝔔Y q r (hΦ q r hq hr hsub)) hWC
    have hQ := hQa T hTL h21T hlevT a le_rfl Φ.U hWC
    obtain ⟨hc, hbs'⟩ := setting_hyps hcs hbs
    exact hexpG γb Φ hΦ Inv i2 iexp hQ σ hV hc hbs' hSb
  have hδU : 0 < δ / 2 / 2 := by positivity
  have hKΓ : 11 * T.L + 2 * (RX + 10) ≤ KΓ := by
    show 11 * T.L + 2 * (50 * R₀.L + 10) ≤ 200 * R₀.L - 20 * T.L
    omega
  obtain ⟨hindK, hRK, hπK⟩ := uf_props hG S mw' hmw hC hD Sb KI hindI fT fM fU
  refine ⟨Ig, ωg, bg, _, h𝔔loc, hfamU, hindK, hradg, hRK, hπK, fun Φ hgood => ⟨?_, hexpΓ Φ hgood⟩,
    fun ι Φ hΦ c c' Z => ?_, fun q hq hqn => ?_⟩
  · -- the setting exists
    exact hSet S hSh hn mw' hmw hC hD hlevT hR2 hRMT hML hR3 𝔔 (h𝔔s hcS') Φ hgood.1
  · -- the entries
    have h1 := entry_le_of_family hRM1 hfamU ι Φ hΦ c c' Z
    rwa [zpow_zero, mul_one] at h1
  · -- (ii)
    intro Sq Iq x hx F
    obtain ⟨u1, u2, u3, u4, u5, u6⟩ := uf_ii S mw' hmw hC hD hsep hKΓ h𝔔loc hδU hfamU hradg Sb q hq hqn x
    exact ⟨u1, u2, u3, u4, u5, fun Φ hgood σ hσ => u6 Φ hgood.1 _ (hexpΓ Φ hgood σ hσ)⟩

end WalkFamilies
end CoreLean

end
