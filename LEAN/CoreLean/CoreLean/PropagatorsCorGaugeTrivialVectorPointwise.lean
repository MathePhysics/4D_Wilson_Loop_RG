module

public import CoreLean.PropagatorsCorGaugeTrivialVectorSecondL2
public import CoreLean.WalkClippedVectorSourceHolder
public import CoreLean.PropagatorsCorGaugeTrivialMixed

@[expose] public section

/-! Physical pointwise vector Green estimates at a gauge-trivial background. -/

namespace CoreLean.WalkLocal

open Lattices SeqDom SFBounds SFBox SFLocal SequenceAverages SequenceOperators SmallFieldBlocks
  VecUnits RegularAverages Transports
open scoped Matrix.Norms.L2Operator

variable {N : ℕ} [NeZero N] {S : SeqDom}
local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "Site[" T "]" => Site (SequenceAverages.N0 T)
local notation "Forms[" T "]" => Form1 N (SequenceAverages.N0 T)
local notation "oneC" => RelativeAverage.oneC (N := N)
set_option quotPrecheck false in
local notation "block[" T "," y "]" =>
  Blk (T).toDomSeq ((T).toDomSeq.sc (Subtype.val y)) (Subtype.val y)

omit [NeZero N] in
private lemma vector_norm_le_sqrt_nsq (J : Fin 4 → Mat) (i : Fin 4) :
    ‖J i‖ ≤ Real.sqrt N * √(nsq J) := by
  refine (opNorm_le_sqrt_mul_hs (J i)).trans
    (mul_le_mul_of_nonneg_left ?_ (Real.sqrt_nonneg _))
  rw [← Real.sqrt_sq (hs_nonneg (J i)), hs_sq]
  exact Real.sqrt_le_sqrt (Finset.single_le_sum (fun k _ => hs2_nonneg (J k)) (Finset.mem_univ i))

omit [NeZero N] in
private lemma nsq_le_four_of_hs (J : Fin 4 → Mat) {M : ℝ}
    (hM : ∀ k, hs (J k) ≤ M) : nsq J ≤ (2 * M) ^ 2 := by
  unfold nsq
  calc
    _ ≤ ∑ _k : Fin 4, M ^ 2 := Finset.sum_le_sum fun k _ => by
      rw [← hs_sq]
      exact pow_le_pow_left₀ (hs_nonneg _) (hM k) 2
    _ = _ := by simp; ring

private lemma tilde_support_of_block (p : Bp S) (z : Site[S])
    (hz : aB S p ≤ (Blocks.dinf z p.1 : ℝ)) : z ∉ block[S,p] := by
  intro h
  have hh := dinf_le_half S h
  have hlt : (Blocks.dinf z p.1 : ℝ) < aB S p := by
    unfold aB
    have hPos : 0 < S.L ^ S.toDomSeq.sc p.1 := pow_pos S.Lpos _
    have hDiv := Nat.div_le_self (S.L ^ S.toDomSeq.sc p.1 - 1) 2
    unfold Blocks.half at hh
    exact_mod_cast (show Blocks.dinf z p.1 < S.L ^ S.toDomSeq.sc p.1 by omega)
  exact (not_lt_of_ge hz) hlt

private lemma vector_block_support (p : Bp S) {J : Forms[S]}
    (hJ : ∀ i z, bc S.toDomSeq z ≠ p.1 → J i z = 0) :
    SuppIn (↑block[S,p] : Set Site[S]) J := by
  intro i z hz
  apply hJ i z
  intro he
  apply hz
  change z ∈ block[S,p]
  simpa only [he] using mem_blk_bc S z

omit [NeZero N] in
private theorem gauge_trivial_pointwise_link_bounds (G : GaugeGroup N)
    (D : Set Site[S]) (u : Site[S] → Matˣ) (hu : ∀ x, u x ∈ G.carrier)
    (A : Forms[S]) {α : ℝ} (hα : α ≤ 1 / 4)
    (hA : RegCovFieldOn S (nearD S D) ((oneC).gauge u) A α) :
    let U := AverageHolo.moveC ((oneC).gauge u) (truncD S D A)
    ∀ μ x (Z : Mat), ‖Ad (U μ x) Z‖ ≤ 2 * ‖Z‖ ∧ ‖Ad (U μ x)⁻¹ Z‖ ≤ 2 * ‖Z‖ := by
  intro U μ x Z
  have hSmall : ‖truncD S D A μ x‖ ≤ 1 / 4 := by
    by_cases hx : x ∈ nearD S D
    · rw [truncD_of_mem hx]
      have hΩ₀ (z : Site[S]) : S.ef z ∈ S.Ω 0 := by rw [S.Ω_zero]; trivial
      simpa only [pow_zero, one_mul] using (hA.value 0 μ x hx (hΩ₀ _) (hΩ₀ _)).trans hα
    · rw [truncD_of_not_mem hx, norm_zero]
      norm_num
  have hU : (((oneC).gauge u) μ x : Mat) ∈ Matrix.unitaryGroup (Fin N) ℂ := by
    apply G.unitary
    change u x * oneC μ x * (u (x + unit _ μ))⁻¹ ∈ G.carrier
    simp only [RelativeAverage.oneC, mul_one]
    exact G.carrier.mul_mem (hu x) (G.carrier.inv_mem (hu _))
  exact Ad_bond_le hU hSmall Z

private lemma pointwise_unit_source_single (U : Config N (SequenceAverages.N0 S))
    (d : Bool) (ν : Fin 4) (J : Forms[S]) :
    vectorSignedDiff d (a0 S : ℂ) U ν J =
      (a0 S : ℂ)⁻¹ • vectorSignedDivergence d S U (Pi.single ν J) := by
  rw [vectorSignedDivergence_single, vectorSignedDiff_scale d (1 : ℂ), inv_one, one_smul,
    vectorSignedDiff_scale]
-- Apply the interior bounds first, then use the scale-zero boundary stencil.
/-- The pointwise value, signed first differences and Laplacian of the
gauge-trivial vector Green operator at uniform physical coefficients. -/
theorem retained_vector_plain_pointwise_of_gauge_trivial (R : SeqDom) (G : GaugeGroup N)
    (hGc : IsClosed G.mats) (hG : G.LieInput) (hconn : IsConnected (G.carrier : Set Matˣ)) :
    ∃ m : ℕ, 2 ≤ m ∧ ∃ αmax r B : ℝ, 0 < αmax ∧ 0 < r ∧ 0 ≤ B ∧
      ∀ S : SeqDom, S.L = R.L → m ≤ S.mM → 21 * R.L ≤ S.R →
      ∀ ΩD : Set (Tor (ellT S.L S.mT)), WideDom S (S.ef ⁻¹' ΩD) →
      ∀ u : Site[S] → Matˣ, (∀ x, u x ∈ G.carrier) →
      ∀ (A : Forms[S]) (α : ℝ), 0 ≤ α → α ≤ αmax →
        (∀ μ x, x ∈ nearD S (S.ef ⁻¹' ΩD) → A μ x ∈ G.lieC) →
        RegCovFieldOn S (nearD S (S.ef ⁻¹' ΩD)) ((oneC).gauge u) A α →
        let D := S.ef ⁻¹' ΩD
        let V := AverageHolo.moveC ((oneC).gauge u) (truncD S D A)
        let F := GsD S hG (fun _ => True) (fun W => LogM (W : Mat)) V 1 D (PairConcrete.aC_ne S)
        ∀ (p : Bp S) (J : Forms[S]) (M : ℝ), 0 ≤ M → (∀ j z, ‖J j z‖ ≤ M) →
          SuppIn (↑block[S,p] : Set Site[S]) J →
          ∀ (b d : Bool) (i κ ν : Fin 4) (x : Site[S]),
            let E := Real.exp (-(r * S.dF (bc S.toDomSeq x) p.1))
            let h := vectorBlockSpacing S x
            let diff (s : Bool) := vectorSignedDiff s (a0 S : ℂ) V
            ‖F J i x‖ ≤ B * h ^ 2 * E * M ∧
            ‖diff b κ (F J) i x‖ ≤ B * h * E * M ∧
            ‖F (diff d ν J) i x‖ ≤ B * h * E * M ∧
            ‖Lap (a0 S : ℂ) V (F J i) x‖ ≤ B * E * M := by
  classical
  obtain ⟨mB, hmB, cB, hcB, WB, WB', TB, TB', hBase⟩ :=
    Gs_bounds_sfG G hGc hG (NeZero.pos N) hconn R.L R.three_le_L
  obtain ⟨mI, _, cI, hcI, WI, WI', TI, TI', hSwap⟩ :=
    Gs_interchange_sfG G hGc hG (NeZero.pos N) hconn R.L R.three_le_L
  obtain ⟨mL, _, cL, hcL, WL, WL', TL, TL', hLap⟩ :=
    Gs_lap_sfG G hGc hG (NeZero.pos N) hconn R.L R.three_le_L
  let m := max mB (max mI mL)
  let c := min (1 / 4) (min cB (min cI cL))
  have hc : 0 < c := lt_min (by norm_num) (lt_min hcB (lt_min hcI hcL))
  let ρ := dsf1 R N
  let r := (7 / 8 : ℝ) * ρ
  have hr : 0 < r := mul_pos (by norm_num) (dsf1_pos R N)
  let cn (T : SeqDom) : ℝ := 864 * Real.sqrt 8 * N * (T.L : ℝ) ^ 8
  let cv := Cv R ρ (vectorCoefficient R N c WB WB' TB TB') (cn R)
  let cg := Cg R ρ (vectorCoefficient R N c WB WB' TB TB') (cn R) c
  let cb := 2 * (R.L : ℝ) * Real.exp (r * (R.L + 4)) *
    Cg R ρ (vectorCoefficient R N c WI WI' TI TI') (cn R) c
  let cf := 8 * Real.exp (r * (R.L + 2)) *
    Cv R ρ (vectorCoefficient R N c WI WI' TI TI') (cn R)
  let cl := CDel R ρ (vectorCoefficient R N c WL WL' TL TL' +
    81 * CZ N * c * (R.L : ℝ) ^ 4 + 6912 * N * (R.L : ℝ) ^ 2) (cn R)
  let K := max 0 (max cv (max cg (max cb (max cf cl))))
  let C := 2 * Real.sqrt N * K
  let B := max C (36 * Real.exp (5 * r) * C)
  have hC : 0 ≤ C := by exact mul_nonneg (by positivity) (le_max_left _ _)
  have hCB : C ≤ B := le_max_left _ _
  refine ⟨m, hmB.trans (le_max_left _ _), c / (R.L : ℝ) ^ 2, r, B,
    div_pos hc (pow_pos (CoreLean.SFBox.SeqDomBox.L_pos' R) _), hr, hC.trans hCB, ?_⟩
  intro S hSL hm hR ΩD hWide u hu A α hα hSmall hAc hA Ω V F
  obtain ⟨hmB, hmI, hmL⟩ : mB ≤ S.mM ∧ mI ≤ S.mM ∧ mL ≤ S.mM := by
    simpa only [m, max_le_iff] using hm
  obtain ⟨hQuarter, hcB', hcI', hcL'⟩ : c ≤ 1 / 4 ∧ c ≤ cB ∧ c ≤ cI ∧ c ≤ cL := by
    simpa only [c, le_min_iff] using le_refl c
  let a := a0 S
  have ha : 0 < a := a0_pos S
  let v (x : Site[S]) := (u x)⁻¹
  let X := truncD S Ω (AdF1 v A)
  obtain ⟨hX, hXc, hCfg⟩ := gauge_trivial_relative_field G hGc hG hconn Ω u hu A hα hAc hA
  have hα' : (S.L : ℝ) ^ 2 * α ≤ c := by
    rw [hSL, mul_comm]
    exact (le_div_iff₀ (pow_pos (CoreLean.SFBox.SeqDomBox.L_pos' R) _)).mp hSmall
  have hReg : RegFieldOn S Ω X c := ⟨fun j x i hx h₀ h₁ =>
    (hX.hA j x i hx h₀ h₁).trans (mul_le_mul_of_nonneg_right hα' (by positivity)),
    fun j x i k hx hx' h₀ h₁ =>
      (hX.hdA j x i k hx hx' h₀ h₁).trans (mul_le_mul_of_nonneg_right hα' (by positivity))⟩
  have rowBase := @hBase S hSL hmB hR X c Ω hWide.hwide hReg hc.le hcB' hXc u hu
  have rowSwap := @hSwap S hSL hmI hR X c Ω hWide.hwide hReg hc.le hcI' hXc u hu
  have rowLap := @hLap S hSL hmL hR X c Ω hWide.hwide hReg hc.le hcL' hXc u hu
  let U := (cfgX (truncD S Ω X)).gauge u
  have hU : U = V := hCfg
  dsimp only [F]
  rw [← hU]
  let P := GsD S hG (fun _ => True) (fun W => LogM (W : Mat)) U 1 Ω (PairConcrete.aC_ne S)
  have hAd (J : Forms[S]) : AdF1 u (AdF1 v J) = J := AdF1_inv u J
  have hAdZero : AdF1 u (0 : Forms[S]) = 0 := by
    funext i x
    simp [AdF1, Ad]
  have hZero (U' : Config N (SequenceAverages.N0 S)) : DsUc U' (0 : Fin 4 → Forms[S]) = 0 := by
    funext i x
    simp [DsUc, Dbw, Ad]
  have hZsq : nsq (0 : Fin 4 → Mat) ≤ (0 : ℝ) ^ 2 := by simp [nsq, hs2, ntr]
  have hRate : 7 / 8 * dsf1 S N = r := by simp only [r, ρ, dsf1_congr hSL N]
  have hCs (w W t T : ℝ) :
      CsV S N (dsf0 S) c (cDec S N (dsf0 S) c (etaW S N w W c) T t (dsf1 S N)) =
        vectorCoefficient R N c w W t T :=
    vectorCoefficient_congr hSL N c w W t T
  have hCv (Cs : ℝ) : Cv S (dsf1 S N) Cs (cn S) = Cv R ρ Cs (cn R) := by
    simp only [Cv, C2, CTh, CF, ρ, cn, dsf1_congr hSL N, c1_congr hSL, hSL]
  have hCg (Cs : ℝ) : Cg S (dsf1 S N) Cs (cn S) c = Cg R ρ Cs (cn R) c := by
    simp only [Cg, Cd, C2, CTh, CF, ρ, cn, dsf1_congr hSL N, c1_congr hSL, hSL]
  have hCl : CDel S (dsf1 S N) (vectorCoefficient R N c WL WL' TL TL' +
      81 * CZ N * c * (S.L : ℝ) ^ 4 + 6912 * N * (S.L : ℝ) ^ 2) (cn S) = cl := by
    simp only [cl, CDel, C2, CTh, CF, ρ, cn, dsf1_congr hSL N, c1_congr hSL, hSL]
  have hKv : cv ≤ K := (le_max_left _ _).trans (le_max_right _ _)
  have hKg : cg ≤ K := (le_max_left _ _).trans ((le_max_right _ _).trans (le_max_right _ _))
  have hKb : cb ≤ K := (le_max_left _ _).trans ((le_max_right _ _).trans
    ((le_max_right _ _).trans (le_max_right _ _)))
  have hKf : cf ≤ K := (le_max_left _ _).trans ((le_max_right _ _).trans
    ((le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _))))
  have hKl : cl ≤ K := (le_max_right _ _).trans ((le_max_right _ _).trans
    ((le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _))))
  have lift (J : Fin 4 → Mat) (i : Fin 4) {k q : ℝ} (hk : k ≤ K) (hq : 0 ≤ q)
      (h : √(nsq J) ≤ 2 * (k * q)) : ‖J i‖ ≤ C * q := by
    refine (vector_norm_le_sqrt_nsq J i).trans ((mul_le_mul_of_nonneg_left
      (h.trans (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hk hq) (by norm_num)))
      (Real.sqrt_nonneg _)).trans_eq ?_)
    dsimp only [C]
    ring
  intro p J M hM hJ hSupp
  let g := AdF1 v J
  have hg (k z) : hs (g k z) ≤ M := by
    refine (hs_le_opNorm (NeZero.pos N) _).trans ?_
    change ‖Ad (u z)⁻¹ (J k z)‖ ≤ M
    rw [SupportCont.opNorm_Ad_unitary (G.unitary _ (G.carrier.inv_mem (hu z)))]
    exact hJ k z
  have hgNorm (z) : nsq (fun k => g k z) ≤ (2 * M) ^ 2 := nsq_le_four_of_hs _ fun k => hg k z
  have hgBlock (k z) (hz : z ∉ block[S,p]) : g k z = 0 := by simp [g, AdF1, Ad, hSupp k z hz]
  have hgTilde (k z) (hz : aB S p ≤ (Blocks.dinf z p.1 : ℝ)) : g k z = 0 :=
    hgBlock k z (tilde_support_of_block p z hz)
  have hArg : AdF1 u g = J := hAd J
  have hM₂ : 0 ≤ 2 * M := mul_nonneg (by norm_num) hM
  let center (x : Site[S]) : Bp S := ⟨bc S.toDomSeq x, bc_mem_detB S x⟩
  have hSp (x : Site[S]) :
      a * aB S (center x) = vectorBlockSpacing S x := by
    simp only [aB, center, a, vectorBlockSpacing, sc_bc]
  let E (x : Site[S]) := Real.exp (-(r * S.dF (bc S.toDomSeq x) p.1))
  let sp := vectorBlockSpacing S
  have hValue (i : Fin 4) (x : Site[S]) : ‖P J i x‖ ≤ C * (sp x ^ 2 * E x * M) := by
    have h := rowBase.1 (center x).2 p.2 (mem_blk_bc S x)
      (J := g) (K := 0) (F := 2 * M) (Γ := 0) hM₂ le_rfl hgTilde
      (fun _ _ _ _ => rfl) hgNorm (fun _ _ => hZsq)
    have hKZ : (fun i => AdF1 u ((0 : Fin 4 → Forms[S]) i)) = 0 := funext fun _ => hAdZero
    rw [hArg, hKZ, hZero, add_zero, hCs, hCv, hRate] at h
    simp only [mul_zero, add_zero] at h
    refine lift (fun j => P J j x) i hKv
      (by have := vectorBlockSpacing_pos S x; dsimp only [E]; positivity) (h.trans_eq ?_)
    dsimp only [sp]
    rw [← hSp x, mul_pow]
    dsimp only [a, aB, cv, center, E]
    rw [Nat.mul_comm 2, pow_mul]
    ring
  have hDiff (b : Bool) (i : Fin 4) (x : Site[S]) (κ : Fin 4) :
      ‖vectorSignedDiff b (a : ℂ) U κ (P J) i x‖ ≤ C * (sp x * E x * M) := by
    have hw : 0 ≤ sp x * E x * M := by
      have := vectorBlockSpacing_pos S x
      dsimp only [E]
      positivity
    cases b
    · have h := rowSwap.1 (center x).2 p.2 (mem_blk_bc S x) (J := g) (F := 2 * M)
        hM₂ hgTilde hgNorm κ
      rw [hArg, hZero, add_zero, hCs, hCg, hRate, hSL] at h
      simp only [vectorSignedDiff_apply, signedDiff, Bool.false_eq_true, ite_false]
      refine lift (fun j => Dbw (a : ℂ) U κ (P J j) x) i hKb hw (h.trans_eq ?_)
      dsimp only [sp]
      rw [← hSp x]
      dsimp only [cb, a, aB, center, E]
      rw [hSL]
      ring
    · have h := rowBase.2 (center x).2 p.2 (mem_blk_bc S x) (J := g) (F := 2 * M)
        hM₂ hgTilde hgNorm κ
      rw [hArg, hZero, add_zero, hCs, hCg, hRate, add_zero] at h
      simp only [vectorSignedDiff_apply, signedDiff, ite_true]
      refine lift (fun j => Dfw (a : ℂ) U κ (P J j) x) i hKg hw (h.trans_eq ?_)
      dsimp only [sp]
      rw [← hSp x]
      dsimp only [a, aB, center, E, cg]
      ring
  have hSource (d : Bool) (i : Fin 4) (x : Site[S]) (ν : Fin 4) :
      ‖P (vectorSignedDiff d (a : ℂ) U ν J) i x‖ ≤ C * (sp x * E x * M) := by
    let K : Fin 4 → Forms[S] := Pi.single ν J
    let Kg (j : Fin 4) := AdF1 v (K j)
    have hKa (j) : AdF1 u (Kg j) = K j := hAd (K j)
    have hKgBlock (j k z) (hz : z ∉ block[S,p]) : Kg j k z = 0 := by
      by_cases hj : j = ν
      · subst j
        simpa only [Kg, K, Pi.single_eq_same] using hgBlock k z hz
      · simp [Kg, K, Pi.single_eq_of_ne hj, AdF1, Ad]
    have hKgNorm (j z) : nsq (fun k => Kg j k z) ≤ (2 * M) ^ 2 := by
      by_cases hj : j = ν
      · subst j
        simpa only [Kg, K, Pi.single_eq_same] using hgNorm z
      · have hgz (k : Fin 4) : Kg j k z = 0 := by simp [Kg, K, Pi.single_eq_of_ne hj, AdF1, Ad]
        have hq : nsq (fun _ : Fin 4 => (0 : Mat)) = 0 := by simp [nsq, hs2, ntr]
        simp only [hgz, hq, sq_nonneg]
    have hRaw : ‖P (vectorSignedDivergence d S U K) i x‖ ≤ C * (a * (sp x * E x * M)) := by
      have hw : 0 ≤ a * (sp x * E x * M) := by
        have := vectorBlockSpacing_pos S x
        dsimp only [E]
        positivity
      cases d
      · have h := rowBase.1 (center x).2 p.2 (mem_blk_bc S x)
          (J := 0) (K := Kg) (F := 0) (Γ := 2 * M) le_rfl hM₂
          (fun _ _ _ => rfl)
          (fun j k z hz => hKgBlock j k z (tilde_support_of_block p z hz))
          (fun _ => hZsq) hKgNorm
        simp only [hAdZero, hKa, zero_add, mul_zero] at h
        rw [hCs, hCv, hRate] at h
        have hDiv : DsUc U K = vectorSignedDivergence false S U K := by
          funext j z
          simp only [DsUc, vectorSignedDivergence, Dd_false]
        rw [hDiv] at h
        refine lift (fun j => P (vectorSignedDivergence false S U K) j x) i hKv hw (h.trans_eq ?_)
        dsimp only [sp]
        rw [← hSp x]
        dsimp only [a, aB, center, E, cv]
        ring
      · have h := rowSwap.2 (center x).2 p.2 (mem_blk_bc S x)
          (K := Kg) (Γ := 2 * M) hM₂ hKgBlock hKgNorm
        simp only [hKa] at h
        rw [hCs, hCv, hRate, hSL] at h
        change √(nsq fun k => P (vectorSignedDivergence true S U K) k x) ≤ _ at h
        refine lift (fun j => P (vectorSignedDivergence true S U K) j x) i hKf hw (h.trans_eq ?_)
        dsimp only [sp]
        rw [← hSp x]
        dsimp only [a, aB, center, E, cf]
        rw [hSL]
        ring
    rw [pointwise_unit_source_single, map_smul, Pi.smul_apply, Pi.smul_apply, norm_smul,
      norm_inv, Complex.norm_real, Real.norm_of_nonneg ha.le]
    refine (mul_le_mul_of_nonneg_left hRaw (inv_nonneg.mpr ha.le)).trans_eq ?_
    field_simp [ha.ne'] <;> ring
  have hLapInside (i : Fin 4) (x : Site[S]) (hx : x ∈ ΩDm S Ω) :
      ‖Lap (a : ℂ) U (P J i) x‖ ≤ C * (E x * M) := by
    have h := rowLap (center x).2 p.2 (mem_blk_bc S x) hx
      (J := g) (F := 2 * M) hM₂ hgTilde hgNorm
    rw [hArg, hZero, add_zero, hCs, hCl, hRate, mul_zero, add_zero] at h
    exact lift (fun j => Lap (a : ℂ) U (P J j) x) i hKl (by dsimp only [E]; positivity) (h.trans_eq (by dsimp only [E]; ring))
  intro b d i κ ν x
  have hSp₀ : 0 ≤ sp x := (vectorBlockSpacing_pos S x).le
  have hE₀ : 0 ≤ E x := (Real.exp_pos _).le
  have mono (f q : ℝ) (hq : 0 ≤ q) (hf : f ≤ C * q) : f ≤ B * q :=
    hf.trans (mul_le_mul_of_nonneg_right hCB hq)
  change ‖P J i x‖ ≤ B * sp x ^ 2 * E x * M ∧
    ‖vectorSignedDiff b (a : ℂ) U κ (P J) i x‖ ≤ B * sp x * E x * M ∧
    ‖P (vectorSignedDiff d (a : ℂ) U ν J) i x‖ ≤ B * sp x * E x * M ∧
    ‖Lap (a : ℂ) U (P J i) x‖ ≤ B * E x * M
  refine ⟨(mono _ _ (by positivity) (hValue i x)).trans_eq (by ring),
    (mono _ _ (by positivity) (hDiff b i x κ)).trans_eq (by ring),
    (mono _ _ (by positivity) (hSource d i x ν)).trans_eq (by ring), ?_⟩
  by_cases hx : x ∈ ΩDm S Ω
  · exact (mono _ _ (by positivity) (hLapInside i x hx)).trans_eq (by ring)
  · have hNo : ∃ k : Fin 4, x ∉ bondsOf Ω k := by
      by_contra hn
      push_neg at hn
      exact hx ⟨(hn 0).1, fun k => (hn k).2⟩
    obtain ⟨k, hk⟩ := hNo
    have hL1 : (1 : ℝ) ≤ R.L := by exact_mod_cast R.Lpos
    have hαsmall : α ≤ 1 / 4 :=
      hSmall.trans ((div_le_self hc.le (one_le_pow₀ hL1)).trans hQuarter)
    have hLink := gauge_trivial_pointwise_link_bounds G Ω u hu A hαsmall hA
    have hLink' : ∀ μ z (Z : Mat), ‖Ad (U μ z) Z‖ ≤ 2 * ‖Z‖ ∧
        ‖Ad (U μ z)⁻¹ Z‖ ≤ 2 * ‖Z‖ := by
      intro μ z Z
      have h := hLink μ z Z
      change ‖Ad ((AverageHolo.moveC ((oneC).gauge u) (truncD S Ω A)) μ z) Z‖ ≤ _ ∧
        ‖Ad ((AverageHolo.moveC ((oneC).gauge u) (truncD S Ω A)) μ z)⁻¹ Z‖ ≤ _ at h
      rw [← hCfg] at h
      exact h
    have hRM : 2 * (S.L : ℝ) ≤ ((S.R * S.L ^ S.mM : ℕ) : ℝ) := by
      have hS : 2 * S.L ≤ S.R := by omega
      exact_mod_cast hS.trans (Nat.le_mul_of_pos_right _ (pow_pos S.Lpos _))
    have he := exterior_vector_laplacian_weighted_le S U Ω hWide hRM hr.le
      (mul_nonneg hC hM) hLink' p (fun _ => P J i)
      (fun _ z => (hValue i z).trans_eq (by dsimp only [E, sp]; ring)) k x hk
    calc
      _ ≤ (36 * Real.exp (5 * r)) * E x * (C * M) := he
      _ = (36 * Real.exp (5 * r) * C) * E x * M := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_max_right _ _) hE₀) hM
-- Use the two backward-output bounds, and translate the observation site for a forward output.
/-- The gauge-trivial mixed vector pointwise bound with either output
and source sign, at the source's transported Hölder modulus. -/
theorem retained_vector_mixed_pointwise_of_gauge_trivial (R : SeqDom) (G : GaugeGroup N)
    (hGc : IsClosed G.mats) (hG : G.LieInput) (hconn : IsConnected (G.carrier : Set Matˣ)) :
    ∃ m : ℕ, 2 ≤ m ∧ ∃ αmax r : ℝ, 0 < αmax ∧ 0 < r ∧
      ∀ ε : ℝ, 0 < ε → ε ≤ 1 → ∃ B : ℝ, 0 ≤ B ∧
      ∀ S : SeqDom, S.L = R.L → m ≤ S.mM → 21 * R.L ≤ S.R →
      ∀ ΩD : Set (Tor (ellT S.L S.mT)), WideDom S (S.ef ⁻¹' ΩD) →
      ∀ u : Site[S] → Matˣ, (∀ x, u x ∈ G.carrier) →
      ∀ (A : Forms[S]) (α : ℝ), 0 ≤ α → α ≤ αmax →
        (∀ μ x, x ∈ nearD S (S.ef ⁻¹' ΩD) → A μ x ∈ G.lieC) →
        RegCovFieldOn S (nearD S (S.ef ⁻¹' ΩD)) ((oneC).gauge u) A α →
        let D := S.ef ⁻¹' ΩD
        let V := AverageHolo.moveC ((oneC).gauge u) (truncD S D A)
        let F := GsD S hG (fun _ => True) (fun W => LogM (W : Mat)) V 1 D (PairConcrete.aC_ne S)
        ∀ (p : Bp S) (J : Forms[S]) (M H : ℝ), 0 ≤ M → 0 ≤ H →
          (∀ j z, ‖J j z‖ ≤ M) →
          (∀ j z, aB S p ≤ (Blocks.dinf z p.1 : ℝ) → J j z = 0) →
          (∀ j, holderNorm S.L (S.toDomSeq.sc p.1) ((oneC).gauge u) ε
            (fun (_ : Unit) z => J j z) ≤ H) →
          ∀ (b d : Bool) (i κ ν : Fin 4) (x : Site[S]),
            let diff (s : Bool) := vectorSignedDiff s (a0 S : ℂ) V
            ‖diff b κ (F (diff d ν J)) i x‖ ≤
              B * Real.exp (-(r * S.dF (bc S.toDomSeq x) p.1)) * (H + M) := by
  classical
  obtain ⟨mB, hmB, cB, hcB, WB, WB', TB, TB', hBackward⟩ :=
    Gs_second_bw_sfG G hGc hG (NeZero.pos N) hconn R.L R.three_le_L
  obtain ⟨mF, _, cF, hcF, WF, WF', TF, TF', hForward⟩ :=
    Gs_second_bwfw_sfG G hGc hG (NeZero.pos N) hconn R.L R.three_le_L
  let m := max mB mF
  let c := min (1 / 4) (min cB cF)
  have hc : 0 < c := lt_min (by norm_num) (lt_min hcB hcF)
  let ρ := dsf1 R N
  let r := (7 / 8 : ℝ) * ρ
  have hr : 0 < r := mul_pos (by norm_num) (dsf1_pos R N)
  refine ⟨m, hmB.trans (le_max_left _ _), c / (R.L : ℝ) ^ 2, r,
    div_pos hc (pow_pos (CoreLean.SFBox.SeqDomBox.L_pos' R) _), hr, ?_⟩
  intro ε hε _
  let β := min ε (1 / 2)
  have hβ : 0 < β := lt_min hε (by norm_num)
  have hβhalf : β ≤ 1 / 2 := min_le_right _ _
  let cn (T : SeqDom) : ℝ := 864 * Real.sqrt 8 * N * (T.L : ℝ) ^ 8
  let kc (T : SeqDom) (W W' Tₒ T' : ℝ) :=
    SFBHyp.C2nd T N 4 (dsf1 T N) (vectorCoefficient T N c W W' Tₒ T') (cn T) c β
  let eB := 2 * Real.exp (r * (R.L + 4))
  let eF := NW R * Real.exp (r * (16 * (R.L : ℝ) ^ 2 + R.L))
  let cb := eB * kc R WB WB' TB TB'
  let cf := eB * (eF * kc R WF WF' TF TF')
  let Q := 2 ^ (16 : ℕ) * (R.L : ℝ) ^ 2 + 4 * (R.L : ℝ) ^ 3 + 16 * c * (R.L : ℝ) ^ 2 + 2
  let K₀ := max |cb| (|cf| * Q)
  let C := 2 * Real.sqrt N * K₀
  let B := max C (eB * C)
  have hK₀ : 0 ≤ K₀ := (abs_nonneg _).trans (le_max_left _ _)
  have hC : 0 ≤ C := mul_nonneg (by positivity) hK₀
  refine ⟨B, hC.trans (le_max_left _ _), ?_⟩
  intro S hSL hm hR ΩD hWide u hu A α hα hSmall hAc hA Ω V F
  obtain ⟨hmB, hmF⟩ : mB ≤ S.mM ∧ mF ≤ S.mM := by simpa only [m, max_le_iff] using hm
  obtain ⟨hcQuarter, hcB', hcF'⟩ : c ≤ 1 / 4 ∧ c ≤ cB ∧ c ≤ cF := by
    simpa only [c, le_min_iff] using le_refl c
  let a := a0 S
  have ha : 0 < a := a0_pos S
  let v (x : Site[S]) := (u x)⁻¹
  let X := truncD S Ω (AdF1 v A)
  obtain ⟨hX, hXc, hCfg⟩ := gauge_trivial_relative_field G hGc hG hconn Ω u hu A hα hAc hA
  have hα' : (S.L : ℝ) ^ 2 * α ≤ c := by
    rw [hSL, mul_comm]
    exact (le_div_iff₀ (pow_pos (CoreLean.SFBox.SeqDomBox.L_pos' R) _)).mp hSmall
  have hReg : RegFieldOn S Ω X c := ⟨fun j x i hx h₀ h₁ =>
    (hX.hA j x i hx h₀ h₁).trans (mul_le_mul_of_nonneg_right hα' (by positivity)),
    fun j x i k hx hx' h₀ h₁ =>
      (hX.hdA j x i k hx hx' h₀ h₁).trans (mul_le_mul_of_nonneg_right hα' (by positivity))⟩
  have rowB := @hBackward S hSL hmB hR X c Ω hWide.hwide hReg hc.le hcB' hXc u hu
  have rowF := @hForward S hSL hmF hR X c Ω hWide.hwide hReg hc.le hcF' hXc u hu
  let U := (cfgX (truncD S Ω X)).gauge u
  have hU : U = V := hCfg
  dsimp only [F]
  rw [← hU]
  let P := GsD S hG (fun _ => True) (fun W => LogM (W : Mat)) U 1 Ω (PairConcrete.aC_ne S)
  have hAd (J : Forms[S]) : AdF1 u (AdF1 v J) = J := AdF1_inv u J
  have hRate : 7 / 8 * dsf1 S N = r := by simp only [r, ρ, dsf1_congr hSL N]
  have hCoeff (w W t T : ℝ) :
      SFBHyp.C2nd S N 4 (dsf1 S N)
          (CsV S N (dsf0 S) c (cDec S N (dsf0 S) c (etaW S N w W c) T t (dsf1 S N)))
          (cn S) c β = kc R w W t T := by
    change kc S w W t T = kc R w W t T
    simp only [kc, cn, SFBHyp.C2nd, C2, CTh, CF, dsf1_congr hSL N,
      vectorCoefficient_congr hSL N, c1_congr hSL, hSL]
  have heB : 2 * Real.exp (r * ((S.L : ℝ) + 4)) = eB := by simp only [eB, hSL]
  intro p J M H hM hH hJ hSupp hHolder b d i κ ν x
  let D (s : Bool) := vectorSignedDiff s (a : ℂ) U
  let E (z : Site[S]) := Real.exp (-(r * S.dF (bc S.toDomSeq z) p.1))
  change ‖D b κ (P (D d ν J)) i x‖ ≤ B * E x * (H + M)
  let K : Fin 4 → Forms[S] := Pi.single ν J
  let Kg (j : Fin 4) := AdF1 v (K j)
  have hKAd (j) : AdF1 u (Kg j) = K j := hAd (K j)
  have hKg0 (j k z) (hz : aB S p ≤ (Blocks.dinf z p.1 : ℝ)) : Kg j k z = 0 := by
    by_cases hj : j = ν
    · subst j
      simp [Kg, K, AdF1, Ad, hSupp k z hz]
    · simp [Kg, K, Pi.single_eq_of_ne hj, AdF1, Ad]
  have hKgNorm (j z) : nsq (fun k => Kg j k z) ≤ (2 * M) ^ 2 := by
    refine nsq_le_four_of_hs _ fun k => ?_
    by_cases hj : j = ν
    · subst j
      refine (hs_le_opNorm (NeZero.pos N) _).trans ?_
      change ‖Ad (u z)⁻¹ (K ν k z)‖ ≤ M
      rw [SupportCont.opNorm_Ad_unitary (G.unitary _ (G.carrier.inv_mem (hu z)))]
      simpa only [K, Pi.single_eq_same] using hJ k z
    · simpa [Kg, K, Pi.single_eq_of_ne hj, AdF1, Ad, CoreLean.SupportCont.hs_zero] using hM
  have hKgMod (j k : Fin 4) (z z' : Site[S]) (hzz' : (Blocks.d1 z z' : ℝ) ≤ aB S p) :
      hs (Kg j k z - Kg j k z') ≤ H * ((Blocks.d1 z z' : ℝ) / aB S p) ^ β := by
    by_cases hj : j = ν
    · subst j
      simp only [Kg, K, Pi.single_eq_same]
      change hs (AdF0 v (J k) z - AdF0 v (J k) z') ≤ _
      exact gauge_trivial_source_modulus G u hu p (J k) (min_le_left _ _) hβ hH
        (hHolder k) z z' hzz'
    · have hz (q : Site[S]) : Kg j k q = 0 := by simp [Kg, K, Pi.single_eq_of_ne hj, AdF1, Ad]
      simp only [hz, sub_self, CoreLean.SupportCont.hs_zero]
      exact mul_nonneg hH (Real.rpow_nonneg
        (div_nonneg (Nat.cast_nonneg _) (aB_pos S p).le) _)
  have hΓ : 0 ≤ 2 * M := mul_nonneg (by norm_num) hM
  have hQ : Lw S c (2 * M) H + 2 * (2 * M) ≤ 2 * (Q * (H + M)) := by
    apply sub_nonneg.mp
    calc
      0 ≤ (2 * (2 ^ (16 : ℕ) * (R.L : ℝ) ^ 2) + 6 * (R.L : ℝ) ^ 3 +
        32 * c * (R.L : ℝ) ^ 2 + 4) * H := by positivity
      _ = _ := by dsimp only [Lw, Q]; rw [hSL]; ring
  have hUnit (s : Bool) : P (D s ν J) = (a : ℂ)⁻¹ • P (vectorSignedDivergence s S U K) := by
    change P (vectorSignedDiff s (a : ℂ) U ν J) = _
    rw [pointwise_unit_source_single, map_smul]
  have hDivB : DsUc U K = vectorSignedDivergence false S U K := by
    funext k z
    simp only [DsUc, vectorSignedDivergence, Dd_false]
  have hBack (z : Site[S]) :
      ‖D false κ (P (D d ν J)) i z‖ ≤ C * E z * (H + M) := by
    let y : Bp S := ⟨bc S.toDomSeq z, bc_mem_detB S z⟩
    have hRaw : √(nsq fun j =>
        Dbw (a : ℂ) U κ (P (vectorSignedDivergence d S U K) j) z) ≤
        a * (2 * K₀ * E z * (H + M)) := by
      have he : 0 ≤ E z := (Real.exp_pos _).le
      cases d
      · have h := rowB y.2 p.2 (mem_blk_bc S z) (K := Kg) (Γ := 2 * M) (Λm := H) (β := β)
          hΓ hH hβ hβhalf hKg0 hKgNorm hKgMod κ
        simp only [hKAd, zero_add] at h
        rw [hDivB, hCoeff, hRate, heB] at h
        refine h.trans ?_
        calc
          _ = (a * cb) * (H + 2 * M) * E z := by dsimp only [cb, E, y, a]; ring
          _ ≤ (a * |cb|) * (2 * (H + M)) * E z := by
            exact mul_le_mul_of_nonneg_right (mul_le_mul
              (mul_le_mul_of_nonneg_left (le_abs_self _) ha.le) (by linarith)
              (add_nonneg hH hΓ) (mul_nonneg ha.le (abs_nonneg _))) he
          _ ≤ (a * K₀) * (2 * (H + M)) * E z := by gcongr; exact le_max_left _ _
          _ = _ := by ring
      · have h := rowF y.2 p.2 (mem_blk_bc S z) (K := Kg) (Γ := 2 * M) (Λm := H) (β := β)
          hΓ hH hβ hβhalf hKg0 hKgNorm hKgMod κ
        simp only [hKAd] at h
        rw [hCoeff, hRate, heB] at h
        change √(nsq fun j => Dbw (a : ℂ) U κ (P (vectorSignedDivergence true S U K) j) z) ≤ _ at h ⊢
        refine h.trans ?_
        calc
          _ = (a * cf) * (Lw S c (2 * M) H + 2 * (2 * M)) * E z := by
            dsimp only [cf, eF, E, y, a, NW]
            rw [hSL]
            ring
          _ ≤ (a * |cf|) * (2 * (Q * (H + M))) * E z := by
            have hLw : 0 ≤ Lw S c (2 * M) H + 2 * (2 * M) := by dsimp only [Lw]; positivity
            exact mul_le_mul_of_nonneg_right (mul_le_mul
              (mul_le_mul_of_nonneg_left (le_abs_self _) ha.le) hQ
              hLw (mul_nonneg ha.le (abs_nonneg _))) he
          _ = (a * (|cf| * Q)) * (2 * (H + M)) * E z := by ring
          _ ≤ (a * K₀) * (2 * (H + M)) * E z := by gcongr; exact le_max_right _ _
          _ = _ := by ring
    rw [hUnit, map_smul, Pi.smul_apply, Pi.smul_apply, norm_smul, norm_inv,
      Complex.norm_real, Real.norm_of_nonneg ha.le]
    simp only [D, vectorSignedDiff_apply, signedDiff, Bool.false_eq_true, ite_false]
    have hNorm := (vector_norm_le_sqrt_nsq
      (fun j => Dbw (a : ℂ) U κ (P (vectorSignedDivergence d S U K) j) z) i).trans
        (mul_le_mul_of_nonneg_left hRaw (Real.sqrt_nonneg _))
    refine (mul_le_mul_of_nonneg_left hNorm (inv_nonneg.mpr ha.le)).trans_eq ?_
    dsimp only [a, C]
    field_simp [(a0_pos S).ne'] <;> ring
  cases b
  · exact (hBack x).trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.exp_pos _).le) (add_nonneg hH hM))
  · have hL₁ : (1 : ℝ) ≤ R.L := by exact_mod_cast R.Lpos
    have hαsmall : α ≤ 1 / 4 :=
      hSmall.trans ((div_le_self hc.le (one_le_pow₀ hL₁)).trans hcQuarter)
    have hLink := gauge_trivial_pointwise_link_bounds G Ω u hu A hαsmall hA
    let z := x + unit _ κ
    let f := P (D d ν J) i
    have hShift :
        Dfw (a : ℂ) U κ f x = -Ad (U κ x) (Dbw (a : ℂ) U κ f z) := by
      have e := congrArg (fun Z : Mat => -Ad (U κ x) Z) (Dbw_eq_Dfw_a S (a : ℂ) U κ f z)
      rw [show z - unit _ κ = x from add_sub_cancel_right _ _] at e
      have ei (Z : Mat) : Ad (U κ x) (Ad (U κ x)⁻¹ Z) = Z := by
        simpa only [inv_inv] using Ad_inv_Ad (U κ x)⁻¹ Z
      simpa only [Ad_neg, neg_neg, ei] using e.symm
    have hDist : S.dF (bc S.toDomSeq x) p.1 ≤ (S.L : ℝ) + 4 + S.dF (bc S.toDomSeq z) p.1 := by
      have hRM : 1 ≤ S.R * S.L ^ S.mM := Nat.mul_pos S.one_le_R (pow_pos S.Lpos _)
      have hx := dF_bc_le S x
      rw [S.dF_comm x] at hx
      have hz := dF_bc_le S z
      have hstep := (dF_unit_le S hRM x κ).1
      linarith only [hx, hz, hstep, S.dF_triangle (bc S.toDomSeq x) x (bc S.toDomSeq z),
        S.dF_triangle x z (bc S.toDomSeq z), S.dF_triangle (bc S.toDomSeq x) (bc S.toDomSeq z) p.1]
    have hw : E z ≤ Real.exp (r * ((R.L : ℝ) + 4)) * E x := by
      rw [← hSL]
      dsimp only [E]
      rw [← Real.exp_add]
      exact Real.exp_le_exp.mpr (by linarith only [mul_le_mul_of_nonneg_left hDist hr.le])
    have hf := hBack z
    simp only [D, vectorSignedDiff_apply, signedDiff, Bool.false_eq_true, ite_false] at hf
    have hh := (hLink κ x (Dbw (a : ℂ) U κ f z)).1
    change ‖Ad (V κ x) (Dbw (a : ℂ) U κ f z)‖ ≤ _ at hh
    rw [← hU] at hh
    have hFinal : ‖Dfw (a : ℂ) U κ f x‖ ≤ B * E x * (H + M) := by
      rw [hShift, norm_neg]
      refine (hh.trans (mul_le_mul_of_nonneg_left hf (by norm_num))).trans ?_
      calc
        _ ≤ 2 * (C * (Real.exp (r * ((R.L : ℝ) + 4)) * E x) * (H + M)) :=
          mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hw hC) (add_nonneg hH hM))
            (by norm_num)
        _ = (eB * C) * E x * (H + M) := by dsimp only [eB]; ring
        _ ≤ _ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
          (le_max_right _ _) (Real.exp_pos _).le) (add_nonneg hH hM)
    simpa only [D, vectorSignedDiff_apply, signedDiff, ite_true, f] using hFinal
-- Join the pointwise profiles at one decay rate and one regularity threshold.
/-- All vector pointwise profiles of the retained propagator theorem
at a gauge-trivial background. -/
theorem retained_vector_pointwise_of_gauge_trivial (R : SeqDom) (G : GaugeGroup N)
    (hGc : IsClosed G.mats) (hG : G.LieInput) (hconn : IsConnected (G.carrier : Set Matˣ)) :
    ∃ m : ℕ, 2 ≤ m ∧ ∃ αmax r B : ℝ, 0 < αmax ∧ 0 < r ∧ 0 ≤ B ∧
      ∀ ε : ℝ, 0 < ε → ε ≤ 1 → ∃ B' : ℝ, 0 ≤ B' ∧
      ∀ S : SeqDom, S.L = R.L → m ≤ S.mM → 21 * R.L ≤ S.R →
      ∀ ΩD : Set (Tor (ellT S.L S.mT)), WideDom S (S.ef ⁻¹' ΩD) →
      ∀ u : Site[S] → Matˣ, (∀ x, u x ∈ G.carrier) →
      ∀ (A : Forms[S]) (α : ℝ), 0 ≤ α → α ≤ αmax →
        (∀ μ x, x ∈ nearD S (S.ef ⁻¹' ΩD) → A μ x ∈ G.lieC) →
        RegCovFieldOn S (nearD S (S.ef ⁻¹' ΩD)) ((oneC).gauge u) A α →
        let U₀ := (oneC).gauge u
        let V := AverageHolo.moveC U₀ (truncD S (S.ef ⁻¹' ΩD) A)
        VectorWalkPointwiseClaims S hG ΩD U₀ V ε B B' r := by
  obtain ⟨mP, hmP, aP, rP, B, haP, hrP, hB, hPlain⟩ :=
    retained_vector_plain_pointwise_of_gauge_trivial R G hGc hG hconn
  obtain ⟨mM, _, aM, rM, haM, hrM, hMixed⟩ :=
    retained_vector_mixed_pointwise_of_gauge_trivial R G hGc hG hconn
  let m := max mP mM
  let a := min aP aM
  let r := min rP rM
  refine ⟨m, hmP.trans (le_max_left _ _), a, r, B, lt_min haP haM, lt_min hrP hrM, hB, ?_⟩
  intro ε hε hε'
  obtain ⟨B', hB', hMixed⟩ := hMixed ε hε hε'
  refine ⟨B', hB', ?_⟩
  intro S hSL hm hR ΩD hW u hu A α hα hSmall hAc hA U₀ V
  have plain := hPlain S hSL ((le_max_left _ _).trans hm) hR ΩD hW u hu A α hα
    (hSmall.trans (min_le_left _ _)) hAc hA
  have mixed := hMixed S hSL ((le_max_right _ _).trans hm) hR ΩD hW u hu A α hα
    (hSmall.trans (min_le_right _ _)) hAc hA
  unfold VectorWalkPointwiseClaims
  intro D a₀ P Δ F p J M hM hJ b d i κ ν x D₁ Jd E hsp
  let dist := S.dF (bc S.toDomSeq x) p.1
  have hd : 0 ≤ dist := S.dF_nonneg _ _
  have hp : Real.exp (-(rP * dist)) ≤ E := Real.exp_le_exp.mpr
    (neg_le_neg (mul_le_mul_of_nonneg_right (min_le_left _ _) hd))
  have hq : Real.exp (-(rM * dist)) ≤ E := Real.exp_le_exp.mpr
    (neg_le_neg (mul_le_mul_of_nonneg_right (min_le_right _ _) hd))
  have hs : 0 ≤ hsp := (vectorBlockSpacing_pos S x).le
  refine ⟨?_, ?_⟩
  · intro hSupp
    obtain ⟨h₀, h₁, h₂, hLap⟩ := plain p J M hM hJ (vector_block_support p hSupp) b d i κ ν x
    exact ⟨h₀.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hp
        (mul_nonneg hB (sq_nonneg _))) hM),
      h₁.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hp (mul_nonneg hB hs)) hM),
      h₂.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hp (mul_nonneg hB hs)) hM),
      hLap.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hp hB) hM)⟩
  · intro hSupp H hH hMod
    exact (mixed p J M H hM hH hJ hSupp hMod b d i κ ν x).trans
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hq hB') (add_nonneg hH hM))

end CoreLean.WalkLocal
