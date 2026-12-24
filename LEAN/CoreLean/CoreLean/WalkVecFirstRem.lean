/-
`eq:first-remainder` of BALABAN_CORE.tex for `G` on `1`-forms at the walk configuration, in the compressed form
(`first_remainder_G_P`), on the fine model: the hypotheses of one cube.
* `hinv_vec`: `πh_□Δ_{𝖺,□}G_□h_□ = πh_□²`, from `P_T_cinv` for the compression of the local sequence (`π_D`, the
  bonds of the Dirichlet domain `Ω_D^□` times `π_𝔤`), since the bonds of the support of `h_□` are bonds of `Ω_D^□`
  (`hW_bond_cubeD`) and `π_𝔤` commutes with `h_□`;
* `hloc_vec`: `πh_□A_sG_□h_□ = πh_□A_{s,□}G_□h_□`, since the operators `A_s = Δ(𝐔) + DD^* + Q^*𝖺Q` of the two
  sequences differ only in `Q^*𝖺Q`, and these coincide at the bonds within `Ma_j` of the centre
  (`constraintOp_local`), which contain the support of `h_□` (`dist_lt_of_hW_ne`).

* `hW_bond_cubeD`, `piF1_hmul`; `Asop`, `DeltaT`, `GsT`, `AsT`; `hinv_vec`, `hloc_vec`;
* `hpart_vec`, `Gfam`, `Afam`, `Pfam`; `first_remainder_vec` (`π_𝔤Δ_𝖺G_0 = π_𝔤 - π_𝔤R_G`, the families over all cubes, `0`
  off `𝒟`).
-/
module

public import CoreLean.WalkConstrLocal3
public import CoreLean.WalkHloc
public import CoreLean.WalkVFacG3
public import CoreLean.WalkIdentitiesP

@[expose] public section

open Set
open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean
namespace WalkLocal

open Lattices SeqDom Blocks SmallFieldBlocks SFBounds WalkBridge SequenceOperators CompressedInverse

variable {N : ℕ}

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ

/-- **The operator `A_s = Δ(𝐔) + DD^* + Q^*𝖺Q`** of a sequence on `1`-forms, with the spacing `a₀` and `𝖺 = 1`. -/
def Asop (T : SeqDom) [NeZero N] {G : GaugeGroup N} (hG : G.LieInput) (U : Config N (SequenceAverages.N0 T)) :
    Module.End ℂ (Form1 N (SequenceAverages.N0 T)) :=
  hessLin ((SequenceAverages.a0 T : ℝ) : ℂ) hG (Complex.ofReal_ne_zero.2 (SequenceAverages.a0_pos T).ne') U +
    D0L ((SequenceAverages.a0 T : ℝ) : ℂ) U ∘ₗ Ds1L ((SequenceAverages.a0 T : ℝ) : ℂ) U +
    SequenceAverages.constraintOp T (fun _ => True) (fun W => LogM (W : Mat)) U ((1 : ℝ) : ℂ)

/-- `π_𝔤` commutes with the multiplication by a real function. -/
lemma piF1_hmul {n : ℕ} [NeZero n] [NeZero N] {G : GaugeGroup N} (hG : G.LieInput) (ΩD : Set (Site n))
    (h : Site n → ℝ) (A : Form1 N n) : piF1 hG ΩD (WalkLocal.HL h A) = WalkLocal.HL h (piF1 hG ΩD A) := by
  funext μ x
  show (bondsOf ΩD μ).indicator (fun x => piProj hG (((h x : ℝ) : ℂ) • A μ x)) x =
    ((h x : ℝ) : ℂ) • (bondsOf ΩD μ).indicator (fun x => piProj hG (A μ x)) x
  by_cases hx : x ∈ bondsOf ΩD μ
  · rw [Set.indicator_of_mem hx, Set.indicator_of_mem hx, proj_smul]
  · rw [Set.indicator_of_notMem hx, Set.indicator_of_notMem hx, smul_zero]

variable {S : SeqDom} (hM : 12 ≤ S.L ^ S.mM) (hR : 12 * S.L ≤ S.R) {q : (WalkBridge.toScales S hM hR).Idx}
  (hq : (WalkBridge.toDomains S hM hR).InD q) {e m' : ℕ} (hme : m' + 1 ≤ e) (heM : e + 1 ≤ S.mM)

/-- The local sequence of the cube (a notation, so that its terms stay syntactic). -/
local notation "TT" => cubeT hM hR hq hme heM

/-- `Δ_{𝖺,□}` of the local sequence as an operator on the `1`-forms of the given sequence. -/
def DeltaT [NeZero N] {G : GaugeGroup N} (hG : G.LieInput) (U : Config N (SequenceAverages.N0 S)) :
    Module.End ℂ (Form1 N (SequenceAverages.N0 S)) :=
  DeltaAD TT hG (fun _ => True) (fun W => LogM (W : Mat)) U 1 (cubeD (S := S) hM hR hq hme heM)
    (Complex.ofReal_ne_zero.2 (SequenceAverages.a0_pos TT).ne')

/-- `G_□` of the local sequence as an operator on the `1`-forms of the given sequence. -/
def GsT [NeZero N] {G : GaugeGroup N} (hG : G.LieInput) (U : Config N (SequenceAverages.N0 S)) :
    Module.End ℂ (Form1 N (SequenceAverages.N0 S)) :=
  GsD TT hG (fun _ => True) (fun W => LogM (W : Mat)) U 1 (cubeD (S := S) hM hR hq hme heM)
    (Complex.ofReal_ne_zero.2 (SequenceAverages.a0_pos TT).ne')

/-- `A_{s,□}` of the local sequence as an operator on the `1`-forms of the given sequence. -/
def AsT [NeZero N] {G : GaugeGroup N} (hG : G.LieInput) (U : Config N (SequenceAverages.N0 S)) :
    Module.End ℂ (Form1 N (SequenceAverages.N0 S)) :=
  Asop TT hG U

include hq in
/-- **The bonds of the support of `h_□` are bonds of the Dirichlet domain of the local sequence.** -/
lemma hW_bond_cubeD {x : Site (SequenceAverages.N0 S)} (h0 : hW S hM hR q x ≠ 0) (μ : Fin 4) :
    x ∈ cubeD (S := S) hM hR hq hme heM ∧ x + unit _ μ ∈ cubeD (S := S) hM hR hq hme heM := by
  have hx := dist_lt_of_hW_ne hM hR h0
  have hpos := sM_pos (S := S) q.1
  have heta := eta_pos (k := S.k) S.Lpos
  have hsum : 0 ≤ 2 * ((S.L ^ e : ℕ) : ℝ) * ∑ i ∈ Finset.Ico 0 (q.1 : ℕ), sp S.L S.k i :=
    mul_nonneg (by positivity) (Finset.sum_nonneg fun i _ => (Lattices.sp_pos (k := S.k) S.Lpos i).le)
  have hρ : ∀ z : Site (SequenceAverages.N0 S), dist (S.ef z) (cubeC hM hR (q := q)) ≤ 2 * sM S q.1 →
      z ∈ cubeD (S := S) hM hR hq hme heM := fun z hz => by
    show dist (S.ef z) (cubeC hM hR (q := q)) ≤
      (5 + (0 : ℕ) : ℝ) * sM S q.1 + 2 * ((S.L ^ e : ℕ) : ℝ) * ∑ i ∈ Finset.Ico 0 (q.1 : ℕ), sp S.L S.k i
    have : (5 + (0 : ℕ) : ℝ) * sM S q.1 = 5 * sM S q.1 := by norm_num
    rw [this]; linarith
  refine ⟨hρ x (by linarith), hρ _ ?_⟩
  have e1 : dist (S.ef (x + unit _ μ)) (S.ef x) = (Blocks.dinf (x + unit _ μ) x : ℝ) * eta S.L S.k := by
    rw [dist_eq_norm]; exact norm_emb_sub S.Lpos (SequenceAverages.N0_eq S) _ x
  have hd : (Blocks.dinf (x + unit _ μ) x : ℝ) ≤ 1 := by exact_mod_cast SFBounds.dinf_add_unit' S x μ
  have heta1 : eta S.L S.k ≤ sM S q.1 := by
    have : sM S q.1 = ((S.L ^ S.mM : ℕ) : ℝ) * ((S.L : ℝ) ^ (q.1 : ℕ) * eta S.L S.k) := by
      simp only [sM, sp]
    rw [this]
    have h1 : (1 : ℝ) ≤ ((S.L ^ S.mM : ℕ) : ℝ) := by exact_mod_cast Nat.one_le_pow _ _ S.Lpos
    have h2 : (1 : ℝ) ≤ (S.L : ℝ) ^ (q.1 : ℕ) := one_le_pow₀ (by exact_mod_cast S.Lpos)
    have h3 := mul_le_mul_of_nonneg_right (one_le_mul_of_one_le_of_one_le h1 h2) heta.le
    rw [one_mul, mul_assoc] at h3
    exact h3
  have htri := dist_triangle (S.ef (x + unit _ μ)) (S.ef x) (cubeC hM hR (q := q))
  have hde : (Blocks.dinf (x + unit _ μ) x : ℝ) * eta S.L S.k ≤ eta S.L S.k := by
    have := mul_le_mul_of_nonneg_right hd heta.le; linarith
  calc dist (S.ef (x + unit _ μ)) (cubeC hM hR (q := q))
      ≤ dist (S.ef (x + unit _ μ)) (S.ef x) + dist (S.ef x) (cubeC hM hR (q := q)) := htri
    _ ≤ sM S q.1 + 2 / 3 * sM S q.1 := by rw [e1]; linarith
    _ ≤ 2 * sM S q.1 := by linarith

include hq in
/-- **`πh_□Δ_{𝖺,□}G_□h_□ = πh_□²`** for one cube, when the compressed kernel of the local sequence is invertible. -/
theorem hinv_vec [NeZero N] {G : GaugeGroup N} (hG : G.LieInput) (U : Config N (SequenceAverages.N0 S))
    (hK : IsUnit (ckern (piF1 hG (cubeD (S := S) hM hR hq hme heM))
      (DeltaAD TT hG (fun _ => True) (fun W => LogM (W : Mat)) U 1 (cubeD (S := S) hM hR hq hme heM)
        (Complex.ofReal_ne_zero.2 (SequenceAverages.a0_pos TT).ne')))) :
    piF1 hG Set.univ * (HL (N := N) (hW S hM hR q) * DeltaT hM hR hq hme heM hG U * GsT hM hR hq hme heM hG U *
      HL (hW S hM hR q)) =
    piF1 hG Set.univ * (HL (N := N) (hW S hM hR q) * HL (hW S hM hR q)) := by
  refine LinearMap.ext fun f => funext fun μ => funext fun x => ?_
  set D := cubeD (S := S) hM hR hq hme heM
  set T := DeltaAD TT hG (fun _ => True) (fun W => LogM (W : Mat)) U 1 D
    (Complex.ofReal_ne_zero.2 (SequenceAverages.a0_pos TT).ne')
  have hP1 := congrFun (congrFun (P_T_cinv (piF1_idem hG D) hK (HL (hW S hM hR q) f)) μ) x
  show (bondsOf Set.univ μ).indicator (fun x => piProj hG (((hW S hM hR q x : ℝ) : ℂ) •
      T (cinv (piF1 hG D) T (HL (hW S hM hR q) f)) μ x)) x =
    (bondsOf Set.univ μ).indicator (fun x => piProj hG (((hW S hM hR q x : ℝ) : ℂ) •
      (((hW S hM hR q x : ℝ) : ℂ) • f μ x))) x
  have hU : x ∈ bondsOf (Set.univ : Set (Site (SequenceAverages.N0 S))) μ := ⟨trivial, trivial⟩
  rw [Set.indicator_of_mem hU, Set.indicator_of_mem hU]
  by_cases h0 : hW S hM hR q x = 0
  · simp [h0]
  have hD : x ∈ bondsOf D μ := hW_bond_cubeD hM hR hq hme heM h0 μ
  change (bondsOf D μ).indicator (fun x => piProj hG (T (cinv (piF1 hG D) T (HL (hW S hM hR q) f)) μ x)) x =
    (bondsOf D μ).indicator (fun x => piProj hG (((hW S hM hR q x : ℝ) : ℂ) • f μ x)) x at hP1
  rw [Set.indicator_of_mem hD, Set.indicator_of_mem hD] at hP1
  rw [proj_smul, hP1, proj_smul, proj_smul, proj_smul]

include hq in
/-- **`πh_□A_sG_□h_□ = πh_□A_{s,□}G_□h_□`** for one cube. -/
theorem hloc_vec [NeZero N] {G : GaugeGroup N} (hG : G.LieInput) (hM2 : 2 ≤ S.mM)
    (hRMS : 2 * (S.L : ℝ) ≤ ((S.R * S.L ^ S.mM : ℕ) : ℝ))
    (hRMT : 2 * ((TT).L : ℝ) ≤ (((TT).R * (TT).L ^ (TT).mM : ℕ) : ℝ))
    (hn : ∀ l, 4 * SequenceAverages.hS S + 4 ≤ MultiscaleAverages.nn (SequenceAverages.hS S) S.mT S.k l)
    (U : Config N (SequenceAverages.N0 S)) (Gq : Module.End ℂ (Form1 N (SequenceAverages.N0 S))) :
    piF1 hG Set.univ * (HL (N := N) (hW S hM hR q) * Asop S hG U * Gq * HL (hW S hM hR q)) =
    piF1 hG Set.univ * (HL (N := N) (hW S hM hR q) * AsT hM hR hq hme heM hG U * Gq * HL (hW S hM hR q)) := by
  refine LinearMap.ext fun f => ?_
  set w := Gq (HL (hW S hM hR q) f)
  have key : HL (hW S hM hR q) (Asop S hG U w) = HL (hW S hM hR q) (Asop TT hG U w) := by
    funext μ x
    show ((hW S hM hR q x : ℝ) : ℂ) • Asop S hG U w μ x = ((hW S hM hR q x : ℝ) : ℂ) • Asop TT hG U w μ x
    by_cases h0 : hW S hM hR q x = 0
    · simp [h0]
    have hx := dist_lt_of_hW_ne hM hR h0
    have hpos := sM_pos (S := S) q.1
    have hc := constraintOp_local hM hR hq hme heM hM2 hRMS hRMT hn U ((1 : ℝ) : ℂ) w
      (x := x) (by linarith) μ
    have e1 : Asop S hG U w μ x = hessLin ((SequenceAverages.a0 S : ℝ) : ℂ) hG
        (Complex.ofReal_ne_zero.2 (SequenceAverages.a0_pos S).ne') U w μ x +
        (D0L ((SequenceAverages.a0 S : ℝ) : ℂ) U ∘ₗ Ds1L ((SequenceAverages.a0 S : ℝ) : ℂ) U) w μ x +
        SequenceAverages.constraintOp S (fun _ => True) (fun W => LogM (W : Mat)) U ((1 : ℝ) : ℂ) w μ x := rfl
    have e2 : Asop TT hG U w μ x = hessLin ((SequenceAverages.a0 S : ℝ) : ℂ) hG
        (Complex.ofReal_ne_zero.2 (SequenceAverages.a0_pos S).ne') U w μ x +
        (D0L ((SequenceAverages.a0 S : ℝ) : ℂ) U ∘ₗ Ds1L ((SequenceAverages.a0 S : ℝ) : ℂ) U) w μ x +
        SequenceAverages.constraintOp TT (fun _ => True) (fun W => LogM (W : Mat)) U ((1 : ℝ) : ℂ) w μ x := rfl
    rw [e1, e2, hc]
  show piF1 hG Set.univ (HL (hW S hM hR q) (Asop S hG U w)) = piF1 hG Set.univ (HL (hW S hM hR q) (Asop TT hG U w))
  rw [key]

/-- **`Σ_□h_□² = 1`** on `1`-forms. -/
theorem hpart_vec {S : SeqDom} (hM : 12 ≤ S.L ^ S.mM) (hR : 12 * S.L ≤ S.R) :
    ∑ q, HL (N := N) (hW S hM hR q) * HL (hW S hM hR q) = 1 := by
  refine LinearMap.ext fun f => funext fun μ => funext fun x => ?_
  rw [LinearMap.sum_apply, Finset.sum_apply, Finset.sum_apply, Module.End.one_apply]
  have e : ∀ q, ((HL (N := N) (n := SequenceAverages.N0 S) (hW S hM hR q) * HL (hW S hM hR q) :
      Module.End ℂ (Fin 4 → Site (SequenceAverages.N0 S) → Mat)) f) μ x =
      (((hW S hM hR q x ^ 2 : ℝ)) : ℂ) • f μ x := fun q => by
    show ((hW S hM hR q x : ℝ) : ℂ) • (((hW S hM hR q x : ℝ) : ℂ) • f μ x) = _
    rw [smul_smul]; push_cast; ring_nf
  simp only [e]
  rw [← Finset.sum_smul, ← Complex.ofReal_sum, hW_sum S hM hR x, Complex.ofReal_one, one_smul]

open scoped Classical in
/-- The local operators `G_□` (`0` off `𝒟`). -/
def Gfam {S : SeqDom} (hM : 12 ≤ S.L ^ S.mM) (hR : 12 * S.L ≤ S.R) {e m' : ℕ} (hme : m' + 1 ≤ e)
    (heM : e + 1 ≤ S.mM) [NeZero N] {G : GaugeGroup N} (hG : G.LieInput) (U : Config N (SequenceAverages.N0 S))
    (q : (WalkBridge.toScales S hM hR).Idx) : Module.End ℂ (Form1 N (SequenceAverages.N0 S)) :=
  if hq : (WalkBridge.toDomains S hM hR).InD q then GsT hM hR hq hme heM hG U else 0

open scoped Classical in
/-- The local operators `A_{s,□}` (`A_s` off `𝒟`). -/
def Afam {S : SeqDom} (hM : 12 ≤ S.L ^ S.mM) (hR : 12 * S.L ≤ S.R) {e m' : ℕ} (hme : m' + 1 ≤ e)
    (heM : e + 1 ≤ S.mM) [NeZero N] {G : GaugeGroup N} (hG : G.LieInput) (U : Config N (SequenceAverages.N0 S))
    (q : (WalkBridge.toScales S hM hR).Idx) : Module.End ℂ (Form1 N (SequenceAverages.N0 S)) :=
  if hq : (WalkBridge.toDomains S hM hR).InD q then AsT hM hR hq hme heM hG U else Asop S hG U

open scoped Classical in
/-- The local projection parts `DP_□D^* = A_{s,□} - Δ_{𝖺,□}` (`0` off `𝒟`). -/
def Pfam {S : SeqDom} (hM : 12 ≤ S.L ^ S.mM) (hR : 12 * S.L ≤ S.R) {e m' : ℕ} (hme : m' + 1 ≤ e)
    (heM : e + 1 ≤ S.mM) [NeZero N] {G : GaugeGroup N} (hG : G.LieInput) (U : Config N (SequenceAverages.N0 S))
    (q : (WalkBridge.toScales S hM hR).Idx) : Module.End ℂ (Form1 N (SequenceAverages.N0 S)) :=
  if hq : (WalkBridge.toDomains S hM hR).InD q then AsT hM hR hq hme heM hG U - DeltaT hM hR hq hme heM hG U else 0

open scoped Classical in
/-- **`eq:first-remainder` for `G` at the walk configuration, compressed**: `π(A_s - P_s)G_0 = π - πR_G` with
`A_s - P_s = Δ_𝖺`, `G_0 = Σ_□h_□G_□h_□`, `R_G = Σ_□W_□G_□h_□`. -/
theorem first_remainder_vec {S : SeqDom} (hM : 12 ≤ S.L ^ S.mM) (hR : 12 * S.L ≤ S.R) {e m' : ℕ}
    (hme : m' + 1 ≤ e) (heM : e + 1 ≤ S.mM) [NeZero N] {G : GaugeGroup N} (hG : G.LieInput)
    (U : Config N (SequenceAverages.N0 S)) (hM2 : 2 ≤ S.mM) (hRMS : 2 * (S.L : ℝ) ≤ ((S.R * S.L ^ S.mM : ℕ) : ℝ))
    (hRMT : ∀ (q : (WalkBridge.toScales S hM hR).Idx) (hq : (WalkBridge.toDomains S hM hR).InD q),
      2 * ((cubeT hM hR hq hme heM).L : ℝ) ≤
        (((cubeT hM hR hq hme heM).R * (cubeT hM hR hq hme heM).L ^ (cubeT hM hR hq hme heM).mM : ℕ) : ℝ))
    (hn : ∀ l, 4 * SequenceAverages.hS S + 4 ≤ MultiscaleAverages.nn (SequenceAverages.hS S) S.mT S.k l)
    (hK : ∀ (q : (WalkBridge.toScales S hM hR).Idx) (hq : (WalkBridge.toDomains S hM hR).InD q),
      IsUnit (ckern (piF1 hG (cubeD (S := S) hM hR hq hme heM))
        (DeltaAD (cubeT hM hR hq hme heM) hG (fun _ => True) (fun W => LogM (W : Mat)) U 1
          (cubeD (S := S) hM hR hq hme heM)
          (Complex.ofReal_ne_zero.2 (SequenceAverages.a0_pos (cubeT hM hR hq hme heM)).ne')))) :
    piF1 hG Set.univ * ((Asop S hG U - (Asop S hG U - DeltaAD S hG (fun _ => True) (fun W => LogM (W : Mat)) U 1
        Set.univ (Complex.ofReal_ne_zero.2 (SequenceAverages.a0_pos S).ne'))) *
      WalkIdentities.G0 (fun q => HL (N := N) (hW S hM hR q)) (Gfam hM hR hme heM hG U)) =
    piF1 hG Set.univ - piF1 hG Set.univ * WalkIdentities.RG (Asop S hG U)
      (Asop S hG U - DeltaAD S hG (fun _ => True) (fun W => LogM (W : Mat)) U 1 Set.univ
        (Complex.ofReal_ne_zero.2 (SequenceAverages.a0_pos S).ne'))
      (Pfam hM hR hme heM hG U) (fun q => HL (N := N) (hW S hM hR q)) (Gfam hM hR hme heM hG U) := by
  refine WalkIdentities.first_remainder_G_P _ _ _ (Afam hM hR hme heM hG U) _ _ _ (fun q => ?_) (fun q => ?_)
    (hpart_vec hM hR)
  · by_cases hq : (WalkBridge.toDomains S hM hR).InD q
    · simp only [Afam, Gfam, dif_pos hq]
      exact hloc_vec hM hR hq hme heM hG hM2 hRMS (hRMT q hq) hn U _
    · simp only [Afam, dif_neg hq]
  · by_cases hq : (WalkBridge.toDomains S hM hR).InD q
    · simp only [Afam, Pfam, Gfam, dif_pos hq, sub_sub_cancel]
      exact hinv_vec hM hR hq hme heM hG U (hK q hq)
    · have h0 : hW S hM hR q = 0 := by
        funext x; simp only [hW, PartitionUnity.Domains.hpu, if_neg hq]; rfl
      have hH : HL (N := N) (n := SequenceAverages.N0 S) (hW S hM hR q) = 0 := by
        rw [h0]; refine LinearMap.ext fun f => funext fun μ => funext fun x => ?_
        show (((0 : Site (SequenceAverages.N0 S) → ℝ) x : ℝ) : ℂ) • f μ x = 0
        simp
      simp only [hH, zero_mul, mul_zero]

end WalkLocal
end CoreLean

end
