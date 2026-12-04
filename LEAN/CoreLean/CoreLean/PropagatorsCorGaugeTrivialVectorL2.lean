import CoreLean.PropagatorsCorGaugeTrivial
import CoreLean.WalkClippedVectorSignedGradientL2

/-! The vector Green estimates at a gauge-trivial background. -/

namespace CoreLean.WalkLocal

open Lattices SeqDom SFBounds SFBox SFLocal SequenceAverages SequenceOperators SmallFieldBlocks VecUnits
open scoped Matrix.Norms.L2Operator

variable {N : ℕ} [NeZero N]
local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "Site[" T "]" => Site (SequenceAverages.N0 T)
local notation "oneC" => RelativeAverage.oneC (N := N)

set_option maxHeartbeats 1600000 in
/-- The vector Green operator at a gauge-trivial background satisfies
the block estimates for values and forward differences, including
sources that are backward divergences, in physical units. -/
theorem vector_l2_kernel_of_gauge_trivial (R : SeqDom) (G : GaugeGroup N)
    (hGc : IsClosed G.mats) (hG : G.LieInput) (hconn : IsConnected (G.carrier : Set Matˣ)) :
    ∃ m : ℕ, 2 ≤ m ∧ ∃ αmax c KoW CW' Koₜ Cₜ : ℝ, 0 < αmax ∧ 0 < c ∧
      ∀ S : SeqDom, S.L = R.L → m ≤ S.mM → 21 * R.L ≤ S.R →
      ∀ ΩD : Set (Tor (ellT S.L S.mT)), WideDom S (S.ef ⁻¹' ΩD) →
      ∀ u : Site[S] → Matˣ, (∀ x, u x ∈ G.carrier) →
      ∀ (A : Form1 N (SequenceAverages.N0 S)) (α : ℝ), 0 ≤ α → α ≤ αmax →
        (∀ μ x, x ∈ nearD S (S.ef ⁻¹' ΩD) → A μ x ∈ G.lieC) →
        RegCovFieldOn S (nearD S (S.ef ⁻¹' ΩD)) ((oneC).gauge u) A α →
        let D := S.ef ⁻¹' ΩD
        let V := AverageHolo.moveC ((oneC).gauge u) (truncD S D A)
        let F := GsD S hG (fun _ => True) (fun W => LogM (W : Mat)) V 1 D (PairConcrete.aC_ne S)
        let ρ := dsf1 S N
        let Cs := CsV S N (dsf0 S) c
          (cDec S N (dsf0 S) c (etaW S N KoW CW' c) Cₜ Koₜ ρ)
        ClippedVectorL2Kernel S V F ρ Cs := by
  obtain ⟨m, hm, c, hc, KoW, CW', Koₜ, Cₜ, hLocal⟩ :=
    Gs_l2_sfG G hGc hG (NeZero.pos N) hconn R.L R.three_le_L
  refine ⟨m, hm, c / (R.L : ℝ) ^ 2, c, KoW, CW', Koₜ, Cₜ,
    div_pos hc (pow_pos (L_pos R) _), hc, ?_⟩
  intro S hSL hm hR ΩD hWide u hu A α hα hSmall hAc hA D V F ρ Cs
  let X := truncD S D (AdF1 (fun x => (u x)⁻¹) A)
  obtain ⟨hX, hXc, hV⟩ := gauge_trivial_relative_field G hGc hG hconn D u hu A hα hAc hA
  have hα' : (S.L : ℝ) ^ 2 * α ≤ c := by
    rw [hSL, mul_comm]
    exact (le_div_iff₀ (pow_pos (L_pos R) _)).mp hSmall
  have hXr : RegFieldOn S D X c := ⟨fun j x i hx h₀ h₁ =>
    (hX.hA j x i hx h₀ h₁).trans (mul_le_mul_of_nonneg_right hα' (by positivity)),
    fun j x i k hx hx' h₀ h₁ =>
      (hX.hdA j x i k hx hx' h₀ h₁).trans (mul_le_mul_of_nonneg_right hα' (by positivity))⟩
  have hRows := @hLocal S hSL hm hR X c D hWide.hwide hXr hc.le le_rfl hXc u hu
  let U' := (cfgX (truncD S D X)).gauge u
  have hEq : U' = V := hV
  dsimp only [F]
  rw [← hEq]
  intro y p
  exact @vector_l2_kernel_of_gauge_rows _ _ S U' U' _ u ρ Cs
    (fun _ _ => rfl) (fun _ _ _ _ => rfl) hRows y p


set_option quotPrecheck false in
local notation "block[" T "," y "]" =>
  Blk (T).toDomSeq ((T).toDomSeq.sc (Subtype.val y)) (Subtype.val y)
local notation "Forms[" T "]" => Form1 N (SequenceAverages.N0 T)

set_option maxHeartbeats 1200000 in
-- Keep the physical spacing factors outside the block norm.
/-- Convert the vector estimates with unit stencils to the physical
derivative rows used by the signed vector bounds. -/
theorem vector_physical_l2_rows_of_kernel {S : SeqDom} (V : Config N (SequenceAverages.N0 S))
    (F : Module.End ℂ (Forms[S])) {ρ C : ℝ} (hKernel : ClippedVectorL2Kernel S V F ρ C)
    (y p : Bp S) (ν κ : Fin 4) (J : Forms[S]) (hJ : SuppIn (↑block[S,p] : Set Site[S]) J) :
    let out (v : Forms[S]) := n2 (restr (↑block[S,y] : Set Site[S]) v)
    let D (b : Bool) := vectorSignedDiff b (a0 S : ℂ) V
    let W := C * Real.exp (4 * ρ) * Real.exp (-(ρ * dB S y p))
    let b := a0 S * aB S y
    let b' := a0 S * aB S p
    out (F J) ≤ W * (b * b' * n2 J) ∧
    out (D true ν (F J)) ≤ (3 * (S.L : ℝ) * W) * (b' * n2 J) ∧
    out (F (D false κ J)) ≤ W * (b * n2 J) ∧
    out (D true ν (F (D false κ J))) ≤ (3 * (S.L : ℝ) * W) * n2 J := by
  intro out D W b b'
  let Y := block[S,y]
  let g (x : Site[S]) : ℝ := if x ∈ Y then 1 else 0
  have hWt : IsWt (↑Y : Set Site[S]) g 1 := by
    constructor
    · intro x hx
      change x ∉ Y at hx
      simp [g, hx]
    · intro x
      dsimp only [g]
      split_ifs <;> norm_num
  have hRestr (f : Forms[S]) : HL g f = restr (↑Y : Set Site[S]) f := by
    funext i x
    by_cases hx : x ∈ Y <;> simp [g, HL_apply, hmul, restr, hx]
  have hZero : SuppIn (↑block[S,p] : Set Site[S]) (0 : Forms[S]) := fun _ _ _ => rfl
  obtain ⟨hVal, hGrad⟩ := hKernel.single V F y.2 p.2 ν κ J 0 hJ hZero g (by norm_num) hWt
  obtain ⟨hSrc, hMix⟩ := hKernel.single V F y.2 p.2 ν κ 0 J hZero hJ g (by norm_num) hWt
  simp only [map_zero, add_zero, n2_zero, mul_one, hRestr] at hVal hGrad
  simp only [n2_zero, mul_zero, zero_add, mul_one, hRestr] at hSrc hMix
  let a := a0 S
  have ha : 0 < a := a0_pos S
  have hScale (v : Forms[S]) : out ((a : ℂ)⁻¹ • v) = a⁻¹ * out v := by
    have hR : restr (↑Y : Set Site[S]) ((a : ℂ)⁻¹ • v) =
        (a : ℂ)⁻¹ • restr (↑Y : Set Site[S]) v := by
      funext i x
      by_cases hx : x ∈ Y <;> simp [restr, hx]
    dsimp only [out]
    rw [hR, n2_smul, norm_inv, Complex.norm_real, Real.norm_of_nonneg ha.le]
  have hD (sign : Bool) (i : Fin 4) (v : Forms[S]) :
      D sign i v = (a : ℂ)⁻¹ • D1L sign V i v := vectorSignedDiff_scale sign _ _ _ _
  have hSource : F (D false κ J) = (a : ℂ)⁻¹ • F (D1L false V κ J) := by
    rw [hD, map_smul]
  have hMixed : D true ν (F (D false κ J)) =
      (a : ℂ)⁻¹ • ((a : ℂ)⁻¹ • D1L true V ν (F (D1L false V κ J))) := by
    rw [hD, hSource, map_smul]
  have hInv := inv_nonneg.mpr ha.le
  refine ⟨?_, ?_, ?_, ?_⟩
  · convert hVal using 1 <;> dsimp [W, b, b', aB, dB] <;> ring
  · rw [hD, hScale]
    refine (mul_le_mul_of_nonneg_left hGrad hInv).trans_eq ?_
    dsimp [W, b', aB, dB, a]
    field_simp [(a0_pos S).ne']
  · rw [hSource, hScale]
    refine (mul_le_mul_of_nonneg_left hSrc hInv).trans_eq ?_
    dsimp [W, b, aB, dB, a]
    field_simp [(a0_pos S).ne']
  · rw [hMixed, hScale, hScale]
    refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hMix hInv) hInv).trans_eq ?_
    dsimp [W, dB, a]
    field_simp [(a0_pos S).ne']


/-- A common coefficient for the value, signed first differences, and mixed block estimates. -/
noncomputable def vectorSignedL2Coefficient (L : ℕ) (ρ C c : ℝ) : ℝ :=
  let A := C * Real.exp (4 * ρ)
  let γ := max 1 (2 * Real.exp (2 * ρ * ((L : ℝ) + 4)) * c)
  max ((L : ℝ) * A) (max ((3 * (L : ℝ) ^ 2 * γ) * A) (max (γ * A) (γ ^ 2 * (3 * (L : ℝ) * A))))

set_option maxHeartbeats 1700000 in
-- Use the source and output transport lemmas after the physical normalization.
/-- Uniformly signed value, first, and mixed block estimates for a
vector Green operator with the small-field block kernel. -/
theorem vector_signed_l2_rows_of_kernel_at {S : SeqDom} (V : Config N (SequenceAverages.N0 S))
    (F : Module.End ℂ (Forms[S])) {ρ τ C c : ℝ} (hC : 0 ≤ C) (hτ : 0 ≤ τ)
    (hτρ : τ ≤ ρ) (hc : 0 ≤ c) (hRM : 1 ≤ S.R * S.L ^ S.mM)
    (hsum : ∀ y : Bp S, ∑ p : Bp S, Real.exp (-(τ * dB S y p)) ≤ c)
    (hAdF : ∀ i x Z, hs (Ad (V i x) Z) ≤ 2 * hs Z)
    (hAdB : ∀ i x Z, hs (Ad (V i x)⁻¹ Z) ≤ 2 * hs Z)
    (hSpacing : ∀ y p : Bp S, aB S p * Real.exp (-(ρ * dB S y p)) ≤
      (S.L : ℝ) * aB S y * Real.exp (-(τ * dB S y p)))
    (hKernel : ClippedVectorL2Kernel S V F ρ C) :
    let B := vectorSignedL2Coefficient S.L ρ C c
    0 ≤ B ∧
      ∀ (y p : Bp S) (s t : Bool) (ν κ : Fin 4) (J : Forms[S]),
        SuppIn (↑block[S,p] : Set Site[S]) J →
        let out (v : Forms[S]) := n2 (restr (↑block[S,y] : Set Site[S]) v)
        let D (b : Bool) := vectorSignedDiff b (a0 S : ℂ) V
        let W := B * Real.exp (-(τ * dB S y p)) * n2 J
        let b := a0 S * aB S y
        out (F J) ≤ b ^ 2 * W ∧
        out (D s ν (F J)) ≤ b * W ∧
        out (F (D t κ J)) ≤ b * W ∧
        out (D s ν (F (D t κ J))) ≤ W := by
  let A := C * Real.exp (4 * ρ)
  let γ := max 1 (2 * Real.exp (2 * ρ * ((S.L : ℝ) + 4)) * c)
  let ks := γ * A
  let kg := (3 * (S.L : ℝ) ^ 2 * γ) * A
  let km := γ ^ 2 * (3 * (S.L : ℝ) * A)
  let kv := (S.L : ℝ) * A
  let B := max kv (max kg (max ks km))
  have hA : 0 ≤ A := mul_nonneg hC (Real.exp_pos _).le
  have hγ : 1 ≤ γ := le_max_left _ _
  have hγ₀ : 0 ≤ γ := zero_le_one.trans hγ
  have hL : 0 ≤ (S.L : ℝ) := Nat.cast_nonneg _
  have hBv : kv ≤ B := le_max_left _ _
  have hBg : kg ≤ B := (le_max_left _ _).trans (le_max_right _ _)
  have hBs : ks ≤ B := (le_max_left _ _).trans ((le_max_right _ _).trans (le_max_right _ _))
  have hBm : km ≤ B := (le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _))
  refine ⟨(mul_nonneg hL hA).trans hBv, ?_⟩
  have hw (y p : Bp S) : Real.exp (-(ρ * dB S y p)) ≤ Real.exp (-(τ * dB S y p)) :=
    Real.exp_le_exp.mpr (neg_le_neg (mul_le_mul_of_nonneg_right hτρ (dB_nonneg S y p)))
  have hsumρ (y : Bp S) : ∑ p : Bp S, Real.exp (-(ρ * dB S y p)) ≤ c :=
    (Finset.sum_le_sum fun p _ => hw y p).trans (hsum y)
  have hKτ : 2 * Real.exp (2 * τ * ((S.L : ℝ) + 4)) * c ≤ γ := by
    refine (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_)
      (by norm_num : (0 : ℝ) ≤ 2)) hc).trans (le_max_right _ _)
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hτρ (by norm_num))
      (by positivity)
  let a := a0 S
  have ha : 0 < a := a0_pos S
  let D (b : Bool) := vectorSignedDiff b (a : ℂ) V
  have hScale (y : Bp S) (v : Forms[S]) :
      n2 (restr (↑block[S,y] : Set Site[S]) ((a : ℂ)⁻¹ • v)) =
        a⁻¹ * n2 (restr (↑block[S,y] : Set Site[S]) v) := by
    have hR : restr (↑block[S,y] : Set Site[S]) ((a : ℂ)⁻¹ • v) =
        (a : ℂ)⁻¹ • restr (↑block[S,y] : Set Site[S]) v := by
      funext i x
      by_cases hx : x ∈ block[S,y] <;> simp [restr, hx]
    rw [hR, n2_smul, norm_inv, Complex.norm_real, Real.norm_of_nonneg ha.le]
  have hSrc (y p : Bp S) (κ : Fin 4) (J : Forms[S]) (hJ : SuppIn (↑block[S,p] : Set Site[S]) J) :
      n2 (restr (↑block[S,y] : Set Site[S]) (F (D false κ J))) ≤
        (a * aB S y * A) * Real.exp (-(τ * dB S y p)) * n2 J := by
    have hr := (vector_physical_l2_rows_of_kernel V F hKernel y p 0 κ J hJ).2.2.1
    refine hr.trans ?_
    calc
      _ ≤ A * Real.exp (-(τ * dB S y p)) * (a * aB S y * n2 J) :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (hw y p) hA)
          (mul_nonneg (mul_nonneg ha.le (aB_pos S y).le) (n2_nonneg _))
      _ = _ := by ring
  have hMix (y p : Bp S) (ν κ : Fin 4) (J : Forms[S]) (hJ : SuppIn (↑block[S,p] : Set Site[S]) J) :
      n2 (restr (↑block[S,y] : Set Site[S]) (D true ν (F (D false κ J)))) ≤
        (3 * (S.L : ℝ) * A) * Real.exp (-(τ * dB S y p)) * n2 J := by
    have hr := (vector_physical_l2_rows_of_kernel V F hKernel y p ν κ J hJ).2.2.2
    refine hr.trans ?_
    calc
      _ = (3 * (S.L : ℝ) * A) * Real.exp (-(ρ * dB S y p)) * n2 J := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (hw y p)
        (mul_nonneg (mul_nonneg (by norm_num) hL) hA)) (n2_nonneg _)
  intro y p s t ν κ J hJ out D' W b
  let w := Real.exp (-(τ * dB S y p))
  let wρ := Real.exp (-(ρ * dB S y p))
  have hI := n2_nonneg J
  have hb : 0 ≤ b := mul_nonneg ha.le (aB_pos S y).le
  have hWy {k : ℝ} (hle : k ≤ B) : k * w * n2 J ≤ W :=
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hle (Real.exp_pos _).le) hI
  refine ⟨?_, ?_, ?_, ?_⟩
  · have hVal := (vector_physical_l2_rows_of_kernel V F hKernel y p ν κ J hJ).1
    refine hVal.trans ?_
    calc
      _ = (a ^ 2 * aB S y * A) * (aB S p * wρ) * n2 J := by dsimp [a, A, wρ]; ring
      _ ≤ (a ^ 2 * aB S y * A) * ((S.L : ℝ) * aB S y * w) * n2 J :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (hSpacing y p)
          (mul_nonneg (mul_nonneg (sq_nonneg a) (aB_pos S y).le) hA)) hI
      _ = b ^ 2 * (kv * w * n2 J) := by dsimp [b, kv, a]; ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (hWy hBv) (sq_nonneg b)
  · have hRow := clipped_vector_signed_gradient_row V F s (hτ.trans hτρ) hC hγ
        (le_max_right _ _) hRM hsumρ hAdB hKernel y p ν J hJ
    change n2 (restr (↑block[S,y] : Set Site[S]) (D' s ν (F J))) ≤ _
    rw [show D' s ν (F J) = (a : ℂ)⁻¹ • D1L s V ν (F J) from vectorSignedDiff_scale s _ _ _ _,
      hScale]
    refine (mul_le_mul_of_nonneg_left hRow (inv_nonneg.mpr ha.le)).trans ?_
    calc
      _ = (a * A * (3 * (S.L : ℝ) * γ)) * (aB S p * wρ) * n2 J := by
        dsimp [a, A, wρ, dB]; field_simp [(a0_pos S).ne']
      _ ≤ (a * A * (3 * (S.L : ℝ) * γ)) * ((S.L : ℝ) * aB S y * w) * n2 J :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (hSpacing y p)
          (by positivity)) hI
      _ = b * (kg * w * n2 J) := by dsimp [b, kg, a]; ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (hWy hBg) hb
  · cases t
    · refine (hSrc y p κ J hJ).trans ?_
      have hle : A ≤ ks := le_mul_of_one_le_left hA hγ
      exact (show (a * aB S y * A) * w * n2 J = b * (A * w * n2 J) by dsimp [a,b]; ring).le.trans
        (mul_le_mul_of_nonneg_left (hWy (hle.trans hBs)) hb)
    · have he := vector_operator_forward_source_l2_at F V (a : ℂ) κ hRM
        (mul_nonneg (mul_nonneg ha.le (aB_pos S y).le) hA) hτ hsum (hAdF κ) y
        (fun p J hJ => hSrc y p κ J hJ) p J hJ
      refine he.trans ?_
      calc
        _ ≤ γ * (a * aB S y * A) * w * n2 J := by gcongr <;> rfl
        _ = b * (ks * w * n2 J) := by dsimp [ks, a, b]; ring
        _ ≤ _ := mul_le_mul_of_nonneg_left (hWy hBs) hb
  · have he := vector_mixed_l2_signed F V (a : ℂ) ν κ hRM
      (mul_nonneg (mul_nonneg (by norm_num) hL) hA) hτ hc hsum (hAdF κ) (hAdB ν)
      (fun y p J hJ => hMix y p ν κ J hJ) y p J hJ s t
    refine he.trans ?_
    have hf {t : Bool} : (if t then 2 * Real.exp (2 * τ * ((S.L : ℝ) + 4)) * c else 1) ≤ γ := by
      cases t <;> simp only [Bool.false_eq_true, ite_false, ite_true, hγ, hKτ]
    have hn {t : Bool} : 0 ≤ (if t then 2 * Real.exp (2 * τ * ((S.L : ℝ) + 4)) * c else 1) := by
      cases t <;> simp only [Bool.false_eq_true, ite_false, ite_true] <;> positivity
    refine hWy ((show _ ≤ km from ?_).trans hBm)
    dsimp [km]
    rw [pow_two]
    have hout : (if s then 1 else 2 * Real.exp (2 * τ * ((S.L : ℝ) + 4)) * c) ≤ γ := by
      cases s
      · exact hKτ
      · exact hγ
    exact mul_le_mul_of_nonneg_right (mul_le_mul hout (hf (t := t)) (hn (t := t)) hγ₀)
      (mul_nonneg (mul_nonneg (by norm_num) hL) hA)


/-- The signed block bounds with their common coefficient packaged as an existence claim. -/
theorem vector_signed_l2_rows_of_kernel {S : SeqDom} (V : Config N (SequenceAverages.N0 S))
    (F : Module.End ℂ (Forms[S])) {ρ τ C c : ℝ} (hC : 0 ≤ C) (hτ : 0 ≤ τ)
    (hτρ : τ ≤ ρ) (hc : 0 ≤ c) (hRM : 1 ≤ S.R * S.L ^ S.mM)
    (hsum : ∀ y : Bp S, ∑ p : Bp S, Real.exp (-(τ * dB S y p)) ≤ c)
    (hAdF : ∀ i x Z, hs (Ad (V i x) Z) ≤ 2 * hs Z)
    (hAdB : ∀ i x Z, hs (Ad (V i x)⁻¹ Z) ≤ 2 * hs Z)
    (hSpacing : ∀ y p : Bp S, aB S p * Real.exp (-(ρ * dB S y p)) ≤
      (S.L : ℝ) * aB S y * Real.exp (-(τ * dB S y p)))
    (hKernel : ClippedVectorL2Kernel S V F ρ C) :
    ∃ B : ℝ, 0 ≤ B ∧
      ∀ (y p : Bp S) (s t : Bool) (ν κ : Fin 4) (J : Forms[S]),
        SuppIn (↑block[S,p] : Set Site[S]) J →
        let out (v : Forms[S]) := n2 (restr (↑block[S,y] : Set Site[S]) v)
        let D (b : Bool) := vectorSignedDiff b (a0 S : ℂ) V
        let W := B * Real.exp (-(τ * dB S y p)) * n2 J
        let b := a0 S * aB S y
        out (F J) ≤ b ^ 2 * W ∧
        out (D s ν (F J)) ≤ b * W ∧
        out (F (D t κ J)) ≤ b * W ∧
        out (D s ν (F (D t κ J))) ≤ W := 
  ⟨_, vector_signed_l2_rows_of_kernel_at V F hC hτ hτρ hc hRM hsum hAdF hAdB hSpacing hKernel⟩

/-- Conjugation by a link of a gauge-trivial small field and by its
inverse each have Hilbert–Schmidt norm at most two. -/
theorem gauge_trivial_vector_link_hs_bounds {S : SeqDom} (G : GaugeGroup N)
    (hGc : IsClosed G.mats) (hG : G.LieInput) (hconn : IsConnected (G.carrier : Set Matˣ))
    (D : Set Site[S]) (u : Site[S] → Matˣ) (hu : ∀ x, u x ∈ G.carrier)
    (A : Forms[S]) {α : ℝ} (hα : 0 ≤ α)
    (hSmall : (S.L : ℝ) ^ 2 * α ≤ 1 / 32)
    (hAc : ∀ μ x, x ∈ nearD S D → A μ x ∈ G.lieC)
    (hA : RegCovFieldOn S (nearD S D) ((oneC).gauge u) A α) :
    let V := AverageHolo.moveC ((oneC).gauge u) (truncD S D A)
    ∀ (μ : Fin 4) (x : Site[S]) (Z : Mat),
      hs (Ad (V μ x) Z) ≤ 2 * hs Z ∧ hs (Ad (V μ x)⁻¹ Z) ≤ 2 * hs Z := by
  let X := truncD S D (AdF1 (fun x => (u x)⁻¹) A)
  obtain ⟨hX, _, hCfg⟩ := gauge_trivial_relative_field G hGc hG hconn D u hu A hα hAc hA
  intro V
  change ∀ (μ : Fin 4) (x : Site[S]) (Z : Mat),
    hs (Ad ((AverageHolo.moveC ((oneC).gauge u) (truncD S D A)) μ x) Z) ≤ 2 * hs Z ∧
    hs (Ad ((AverageHolo.moveC ((oneC).gauge u) (truncD S D A)) μ x)⁻¹ Z) ≤ 2 * hs Z
  rw [← hCfg]
  have hΩ (z : Site[S]) : S.ef z ∈ S.Ω 0 := by simp [S.Ω_zero]
  have hX32 (μ : Fin 4) (x : Site[S]) : ‖truncD S D X μ x‖ ≤ 1 / 32 := by
    by_cases hx : x ∈ nearD S D
    · rw [truncD_of_mem hx]
      have h : ‖X μ x‖ ≤ (S.L : ℝ) ^ 2 * α := by
        simpa using hX.hA 0 x μ hx (hΩ x) (hΩ _)
      exact h.trans hSmall
    · rw [truncD_of_not_mem hx, norm_zero]
      norm_num
  have hU (x : Site[S]) : (u x : Mat) ∈ Matrix.unitaryGroup (Fin N) ℂ := G.unitary _ (hu x)
  have hUi (x : Site[S]) : (((u x)⁻¹ : Matˣ) : Mat) ∈ Matrix.unitaryGroup (Fin N) ℂ :=
    G.unitary _ (G.carrier.inv_mem (hu x))
  let U := cfgX (truncD S D X)
  have hFw (μ : Fin 4) (x : Site[S]) (Z : Mat) : hs (Ad (U μ x) Z) ≤ 2 * hs Z := by
    have h := hs_Ad_exp_sub_le (hX32 μ x) Z
    have h' := hs_add_le (Ad (U μ x) Z - Z) Z
    rw [sub_add_cancel] at h'
    have h'' := mul_le_mul_of_nonneg_right (hX32 μ x) (hs_nonneg Z)
    change hs (Ad (U μ x) Z - Z) ≤ 6 * ‖truncD S D X μ x‖ * hs Z at h
    linarith [hs_nonneg Z]
  intro μ x Z
  let y := x + unit (SequenceAverages.N0 S) μ
  change hs (Ad (u x * U μ x * (u y)⁻¹) Z) ≤ 2 * hs Z ∧
    hs (Ad (u x * U μ x * (u y)⁻¹)⁻¹ Z) ≤ 2 * hs Z
  constructor
  · simp only [Ad_mul, hs_Ad_unitary (hU x)]
    exact (hFw μ x _).trans_eq (congrArg (2 * ·) (hs_Ad_unitary (hUi y) Z))
  · simp only [mul_inv_rev, inv_inv, Ad_mul, hs_Ad_unitary (hU y)]
    have h := hs_Ad_inv_le (hX32 μ x) (Ad (u x)⁻¹ Z)
    rw [hs_Ad_unitary (hUi x)] at h
    exact h

end CoreLean.WalkLocal
