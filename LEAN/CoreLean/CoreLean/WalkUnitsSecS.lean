/-
`lem:walk-units`(iii), the sup bounds, on the given sequence (BALABAN_CORE.tex, `eq:unit-second-bounds`, first line):
for `y ∈ ptsQ`, `x ∈ Δ(y)`, `y' ∈ ptsQt`, and `λ` supported in `Δ̃(y')` with `‖λ‖_∞ ≤ F` and the Hölder norm `H_λ` at
the scale `j(y')` formed with the transports of `𝐔`.

The values at `x` are those of the local sequence at `V` with the argument `λ' = Ad_{u⁻¹}λ` (`FL_gauge`, `factor_U`,
and `𝒟'` commutes with the gauge transformation at the sites of the support of `h_□`, `hmulDd_gauge`); `λ'` is
supported in `Δ̃(y')` of the local sequence (`ptsQt_T`), bounded by `F`, and has the modulus `H_λ + 12Lα₁F` at the
scale `j(y')` (`holderNorm_cmp_end2`, `mod_of_holder`); the frame bounds are `sup_DFD`, `sup_EDp`, and the weighted
distance of the local sequence is at least the given one (`dF_cube_ge`).

* `hmulDd_gauge`;
* `units_iii_DFD_S`, `units_iii_EDp_S`.
-/
module

public import CoreLean.WalkUnitsSecG

@[expose] public section

open Set
open scoped Matrix.Norms.L2Operator
open Matrix

noncomputable section

namespace CoreLean
namespace WalkLocal

open Lattices SmallFieldBlocks SmallFieldDecay SFBounds SequenceOperators SFBox WalkBridge PartitionUnity

variable {N : ℕ}

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "GLN" => (Matrix (Fin N) (Fin N) ℂ)ˣ

section Gauge

variable {T : SeqDom}

/-- **`h𝒟'λ` at `𝐔` is `Ad_u` of `h𝒟'λ'` at `V`**, `λ' = Ad_{u⁻¹}λ`, when the bonds at the sites of the support of `h`
agree (`Dd_gauge_at`). -/
lemma hmulDd_gauge [NeZero N] (ΩD : Set (Site (SequenceAverages.N0 T))) (U V : Config N (SequenceAverages.N0 T))
    (u : Site (SequenceAverages.N0 T) → GLN) (hbond : ∀ μ z, z ∈ nearD T ΩD → U μ z = V.gauge u μ z)
    (h : Site (SequenceAverages.N0 T) → ℝ) (hhD : ∀ z, h z ≠ 0 → z ∈ ΩD) (b' : Bool) (ν : Fin 4)
    (lam : Site (SequenceAverages.N0 T) → Mat) :
    SFCov.AdL0 T (fun x => (u x)⁻¹) (hmul h (Dd b' U ν lam)) =
      hmul h (Dd b' V ν (SFCov.AdL0 T (fun x => (u x)⁻¹) lam)) := by
  funext z
  simp only [SFCov.AdL0_apply, hmul, Ad_smul]
  by_cases hz : h z = 0
  · simp [hz]
  congr 1
  have hzD := hhD z hz
  have hl : lam = fun p => Ad (u p) (SFCov.AdL0 T (fun x => (u x)⁻¹) lam p) := by
    funext p; simp only [SFCov.AdL0_apply]; rw [← Ad_mul, mul_inv_cancel, Ad_one]
  have hg := Dd_gauge_at b' U V u ν z (hbond ν z (mem_nearD_of_mem hzD)) (hbond ν _ (CoreLean.SFBounds.sub_unit_mem_nearD hzD ν))
    (SFCov.AdL0 T (fun x => (u x)⁻¹) lam)
  have e : Dd b' U ν lam z = Ad (u z) (Dd b' V ν (SFCov.AdL0 T (fun x => (u x)⁻¹) lam) z) :=
    (congrArg (fun l => Dd b' U ν l z) hl).trans hg
  rw [e, ← Ad_mul, inv_mul_cancel, Ad_one]
  rfl

end Gauge

lemma nonneg_of_le_mul_exp {a K e : ℝ} (ha : 0 ≤ a) (h : a ≤ K * e) (he : 0 < e) : 0 ≤ K := by
  by_contra hc
  push_neg at hc
  nlinarith [mul_neg_of_neg_of_pos hc he]

variable {S : SeqDom} (hM : 12 ≤ S.L ^ S.mM) (hR : 12 * S.L ≤ S.R) {q : (WalkBridge.toScales S hM hR).Idx}
  (hq : (WalkBridge.toDomains S hM hR).InD q) {e m' : ℕ} (hme : m' + 1 ≤ e) (heM : e + 1 ≤ S.mM)
/-- **`lem:walk-units`(iii), `|𝒟F𝒟'λ(x)|` on the given sequence.** -/
theorem units_iii_DFD_S [NeZero N] (hM3 : 3 ≤ S.mM) (U : Config N (SequenceAverages.N0 S))
    (B : Fin 4 → Site (SequenceAverages.N0 S) → Mat) (u : Site (SequenceAverages.N0 S) → GLN)
    (hu : ∀ x, ((u x : GLN) : Mat) ∈ Matrix.unitaryGroup (Fin N) ℂ) {α₁ η δ : ℝ}
    (H : ScalarHyp (cubeT hM hR hq hme heM) (truncD (cubeT hM hR hq hme heM) (cubeD (S := S) hM hR hq hme heM) B) α₁
      (Wf (cubeT hM hR hq hme heM) (cfgX (truncD (cubeT hM hR hq hme heM) (cubeD (S := S) hM hR hq hme heM) B))) η
      (cubeD (S := S) hM hR hq hme heM) δ)
    (hGp : Gp' (cubeT hM hR hq hme heM).toDomSeq U (Wf (cubeT hM hR hq hme heM) U) (cubeD (S := S) hM hR hq hme heM) =
      SFCov.AdL0 (cubeT hM hR hq hme heM) u *
        Gp' (cubeT hM hR hq hme heM).toDomSeq (cfgX (truncD (cubeT hM hR hq hme heM) (cubeD (S := S) hM hR hq hme heM) B))
          (Wf (cubeT hM hR hq hme heM) (cfgX (truncD (cubeT hM hR hq hme heM) (cubeD (S := S) hM hR hq hme heM) B)))
          (cubeD (S := S) hM hR hq hme heM) * SFCov.AdL0 (cubeT hM hR hq hme heM) (fun x => (u x)⁻¹))
    (hbond : ∀ μ z, z ∈ nearD (cubeT hM hR hq hme heM) (cubeD (S := S) hM hR hq hme heM) →
      U μ z = (cfgX (truncD (cubeT hM hR hq hme heM) (cubeD (S := S) hM hR hq hme heM) B)).gauge u μ z)
    {C1 : ℝ} (hC10 : 0 ≤ C1) (hC1 : ∀ x y, |prof x - prof y| ≤ C1 * |x - y|)
    {y : Site (SequenceAverages.N0 S)} (hy : y ∈ ptsQ hM hR (q := q)) {x : Site (SequenceAverages.N0 S)}
    (hx : bc S.toDomSeq x = y) {y' : Site (SequenceAverages.N0 S)} (hy' : y' ∈ ptsQt hM hR (q := q))
    {lam : Site (SequenceAverages.N0 S) → Mat} {F Hl β : ℝ} (hF : 0 ≤ F) (hHl0 : 0 ≤ Hl) (hβ0 : 0 < β)
    (hβ1 : β ≤ 1 / 2)
    (hsupp : ∀ x', (S.L : ℝ) ^ (S.toDomSeq).sc y' ≤ (Blocks.dinf x' y' : ℝ) → lam x' = 0)
    (hbd : ∀ x', ‖lam x'‖ ≤ F)
    (hHl : Transports.holderNorm S.L ((S.toDomSeq).sc y') U β (fun (_ : Unit) => lam) ≤ Hl)
    (b : Bool) (κ : Fin 4) (b' : Bool) (ν : Fin 4) :
    hs (Dd b U κ (FU hM hR hq hme heM U (Dd b' U ν lam)) x) ≤
      (KDV1 (cubeT hM hR hq hme heM) N δ α₁ β F
          (Hl + 12 * (cubeT hM hR hq hme heM).L * α₁ * F +
            mh1 hM hR (q := q) C1 * ((cubeT hM hR hq hme heM).L : ℝ) ^ (S.toDomSeq).sc y' * F) +
        2 * (cubeT hM hR hq hme heM).L * Real.exp (7 / 8 * δ * ((cubeT hM hR hq hme heM).L + 4)) *
          Cg (cubeT hM hR hq hme heM) δ (Csc (cubeT hM hR hq hme heM) N)
            (4 * N * ((cubeT hM hR hq hme heM).L : ℝ) ^ 4) α₁ *
          ((cubeT hM hR hq hme heM).L : ℝ) ^ (S.toDomSeq).sc y * NSf (cubeT hM hR hq hme heM) δ *
            (mh1 hM hR (q := q) C1 * (2 * F)) +
        mh1 hM hR (q := q) C1 * (Cv (cubeT hM hR hq hme heM) δ (Csc (cubeT hM hR hq hme heM) N)
            (4 * N * ((cubeT hM hR hq hme heM).L : ℝ) ^ 4) *
            ((cubeT hM hR hq hme heM).L : ℝ) ^ (S.toDomSeq).sc y * NSf (cubeT hM hR hq hme heM) δ * (2 * F) +
          Cv (cubeT hM hR hq hme heM) δ (Csc (cubeT hM hR hq hme heM) N)
            (4 * N * ((cubeT hM hR hq hme heM).L : ℝ) ^ 4) *
            ((cubeT hM hR hq hme heM).L : ℝ) ^ (2 * (S.toDomSeq).sc y) * NSf (cubeT hM hR hq hme heM) δ *
              (mh1 hM hR (q := q) C1 * (2 * F)))) *
        Real.exp (-(7 / 8 * δ * S.dF y y')) := by
  classical
  set T := cubeT hM hR hq hme heM with hT
  set ΩD := cubeD (S := S) hM hR hq hme heM
  set X := truncD T ΩD B
  set V := cfgX X
  set h := hW S hM hR q
  set m1 := mh1 hM hR (q := q) C1
  have hδ := H.hδ0
  have hα0 := H.hα0
  have hN : 0 < N := Nat.pos_of_ne_zero (NeZero.ne N)
  have hL1 : (1 : ℝ) ≤ S.L := by exact_mod_cast (show 1 ≤ S.L by have := S.three_le_L; omega)
  have hh1 : ∀ z, |h z| ≤ 1 := hW_abs_le hM hR hq
  have hm1 : ∀ μ z, |h (z + unit _ μ) - h z| ≤ m1 ∧ |h (z - unit _ μ) - h z| ≤ m1 := fun μ z =>
    hW_first hM hR hC10 hC1 q z μ
  have hhD : ∀ z, h z ≠ 0 → z ∈ ΩD := fun z hz => hW_mem_cubeD hM hR hq hme heM hz
  have hxD : x ∈ ΩD := ptsQ_mem_cubeD hM hR hq hme heM hM3 hy hx
  obtain ⟨hyT, hscy⟩ := ptsQ_T hM hR hq hme heM hM3 hy
  obtain ⟨hyT', hscy'⟩ := ptsQt_T hM hR hq hme heM hM3 hy'
  -- `x` in the block of `y` of the local sequence
  have hWc := isWalkCube_of_InD hM hR hq
  have hsMp := sM_pos (S := S) q.1
  have hscx : T.toDomSeq.sc x = S.toDomSeq.sc x :=
    sc_local_eq (cubeLoc hM hR hme heM (r := 0) hq) fun n => agree hR hme heM (le_refl 0 |>.trans (by norm_num)) hWc
      x ((near_of_ptsQ hM hR hq hM3 hy hx).trans (by push_cast; linarith)) n
  have hbcT : bc T.toDomSeq x = y := by
    have : bc T.toDomSeq x = bc S.toDomSeq x := by unfold bc; rw [hscx]; rfl
    rw [this, hx]
  have hxT : x ∈ Blk T.toDomSeq (T.toDomSeq.sc y) y := by
    have := mem_blk_bc T x
    rwa [hbcT] at this
  -- the gauge transformation
  set lam' := SFCov.AdL0 T (fun z => (u z)⁻¹) lam with hlam'
  have hgauge : hs (Dd b U κ (FU hM hR hq hme heM U (Dd b' U ν lam)) x) =
      hs (Dd b V κ (FL T V (Wf T V) ΩD h (Dd b' V ν lam')) x) := by
    have hF1 := FL_gauge (T := T) ΩD U V u hGp h (Dd b' U ν lam)
    have e1 : hmul h (SFCov.AdL0 T (fun z => (u z)⁻¹) (Dd b' U ν lam)) = hmul h (Dd b' V ν lam') :=
      (hmul_AdL0 (S := T) (fun z => (u z)⁻¹) h (Dd b' U ν lam)).trans (hmulDd_gauge ΩD U V u hbond h hhD b' ν lam)
    have hF2 : FL T V (Wf T V) ΩD h (SFCov.AdL0 T (fun z => (u z)⁻¹) (Dd b' U ν lam)) =
        FL T V (Wf T V) ΩD h (Dd b' V ν lam') :=
      congrArg (fun w => hmul h (Gp' T.toDomSeq V (Wf T V) ΩD w)) e1
    have hF : FU hM hR hq hme heM U (Dd b' U ν lam) =
        SFCov.AdL0 T u (FL T V (Wf T V) ΩD h (Dd b' V ν lam')) :=
      hF1.trans (congrArg (SFCov.AdL0 T u) hF2)
    have hx1 : x - unit _ κ ∈ nearD T ΩD := CoreLean.SFBounds.sub_unit_mem_nearD hxD κ
    calc hs (Dd b U κ (FU hM hR hq hme heM U (Dd b' U ν lam)) x)
        = hs (Dd b U κ (SFCov.AdL0 T u (FL T V (Wf T V) ΩD h (Dd b' V ν lam'))) x) :=
          congrArg (fun F => hs (Dd b U κ F x)) hF
      _ = hs (Ad (u x) (Dd b V κ (FL T V (Wf T V) ΩD h (Dd b' V ν lam')) x)) :=
          congrArg hs (Dd_gauge_at b U V u κ x (hbond κ x (mem_nearD_of_mem hxD)) (hbond κ _ hx1) _)
      _ = _ := hs_Ad_unitary (hu x) _
  rw [hgauge]
  -- the argument in the frame
  have hAd0 : ∀ (W' : GLN), Ad W' (0 : Mat) = 0 := fun W' => by simpa using Ad_smul W' (0 : ℂ) (0 : Mat)
  have hsuppT : ∀ x', (T.L : ℝ) ^ T.toDomSeq.sc y' ≤ (Blocks.dinf x' y' : ℝ) → lam' x' = 0 := fun x' hx' => by
    rw [hscy'] at hx'
    show Ad (u x')⁻¹ (lam x') = 0
    rw [hsupp x' hx', hAd0]
  have hbdT : ∀ x', hs (lam' x') ≤ F := fun x' => by
    show hs (Ad (u x')⁻¹ (lam x')) ≤ F
    have e := hs_Ad_unitary (hu x') (Ad (u x')⁻¹ (lam x'))
    rw [← Ad_mul, mul_inv_cancel, Ad_one] at e
    rw [← e]
    exact (hs_le_opNorm hN _).trans (hbd x')
  -- the modulus of the argument
  have hα32 : 32 * T.L * α₁ ≤ 1 := by
    have h64 := H.hα
    have : 32 * (T.L : ℝ) * α₁ ≤ 64 * (T.L : ℝ) ^ 2 * α₁ := by
      have hL1' : (1 : ℝ) ≤ T.L := hL1
      nlinarith [mul_nonneg hα0 (by linarith : (0 : ℝ) ≤ T.L)]
    linarith
  have hRM3 : 3 * (T.L : ℝ) ≤ ((T.R * T.L ^ T.mM : ℕ) : ℝ) := by
    have h8 := H.hRM8
    have hL1' : (1 : ℝ) ≤ T.L := hL1
    nlinarith
  have hi : (S.toDomSeq).sc y' ≤ T.k := hscy' ▸ (T.toDomSeq).sc_le y'
  have hsupp' : ∀ x', lam x' ≠ 0 → (Blocks.dinf x' y' : ℝ) < (S.L : ℝ) ^ (S.toDomSeq).sc y' := fun x' hx => by
    by_contra hc; push_neg at hc; exact hx (hsupp x' hc)
  have hnear : ∀ p, (Blocks.dinf p y' : ℝ) ≤ 3 * (S.L : ℝ) ^ (S.toDomSeq).sc y' → p ∈ nearD T ΩD := fun p hp =>
    mem_nearD_of_mem (ptsQt_cubeD hM hR hq hme heM hM3 hy' hp)
  have hpairs : ∀ x0 x1 (γ : List (Bond (SequenceAverages.N0 T))), x0 ≠ x1 →
      Blocks.d1 x0 x1 ≤ T.L ^ (S.toDomSeq).sc y' → Transports.IsShortest x0 x1 γ → lam x1 ≠ 0 →
        (∀ bd ∈ γ, U.val bd = ((cfgX X).gauge u).val bd) ∧
          ∃ z, T.ef z ∈ T.Ω ((S.toDomSeq).sc y') ∧ Blocks.dinf x1 z ≤ T.L ^ (S.toDomSeq).sc y' := by
    intro x0 x1 γ hne hd hγ hfx
    have hx'y := hsupp' x1 hfx
    have hdR : (Blocks.d1 x0 x1 : ℝ) ≤ (S.L : ℝ) ^ (S.toDomSeq).sc y' := by exact_mod_cast hd
    have hbtw := Transports.between_of_shortest hγ
    have hp : ∀ p, Blocks.d1 x0 p + Blocks.d1 p x1 = Blocks.d1 x0 x1 → p ∈ nearD T ΩD := fun p hp => by
      have h1 : (@Blocks.d1 (SequenceAverages.N0 S) p x1 : ℝ) ≤ @Blocks.d1 (SequenceAverages.N0 S) x0 x1 := by
        exact_mod_cast (show Blocks.d1 p x1 ≤ Blocks.d1 x0 x1 by omega)
      have t1 : (@Blocks.dinf (SequenceAverages.N0 S) p y' : ℝ) ≤
          @Blocks.dinf (SequenceAverages.N0 S) p x1 + @Blocks.dinf (SequenceAverages.N0 S) x1 y' := by
        exact_mod_cast Blocks.dinf_triangle p x1 y'
      have t2 : (@Blocks.dinf (SequenceAverages.N0 S) p x1 : ℝ) ≤ @Blocks.d1 (SequenceAverages.N0 S) p x1 := by
        exact_mod_cast Blocks.dinf_le_d1 p x1
      have hdR' : (@Blocks.d1 (SequenceAverages.N0 S) x0 x1 : ℝ) ≤ (S.L : ℝ) ^ (S.toDomSeq).sc y' := hdR
      exact hnear p (by linarith)
    refine ⟨fun bd hbd => val_gauge_of_near U V u (nearD T ΩD) hbond bd (hp _ (hbtw bd hbd).1)
      (hp _ (hbtw bd hbd).2), y', hscy' ▸ T.ef_mem_sc y', ?_⟩
    have : (Blocks.dinf x1 y' : ℝ) ≤ (S.L : ℝ) ^ (S.toDomSeq).sc y' := hx'y.le
    exact_mod_cast this
  have hcmp := Transports.holderNorm_cmp_end2 T H.hX hα0 hα32 hRM3 hi U u hu hβ0.le (by linarith) lam hbd hpairs
  have hH2 : Transports.holderNorm T.L ((S.toDomSeq).sc y')
      ((SmallPlaquettes.triv : Config N (SequenceAverages.N0 T)).gauge u) β (fun (_ : Unit) => lam) ≤
      Hl + 12 * T.L * α₁ * F := hcmp.trans (add_le_add hHl le_rfl)
  have hmodT : ∀ (a c : Site (SequenceAverages.N0 T)), (Blocks.d1 a c : ℝ) ≤ (T.L : ℝ) ^ T.toDomSeq.sc y' →
      hs (lam' a - lam' c) ≤ (Hl + 12 * T.L * α₁ * F) * ((Blocks.d1 a c : ℝ) / (T.L : ℝ) ^ T.toDomSeq.sc y') ^ β :=
    fun a c hac => by
      rw [hscy'] at hac ⊢
      have hac' : Blocks.d1 a c ≤ T.L ^ (S.toDomSeq).sc y' := by exact_mod_cast hac
      exact Transports.mod_of_holder hN u hu lam hH2 a c hac'
  -- the frame bound
  have hΛm : 0 ≤ Hl + 12 * T.L * α₁ * F := by positivity
  have hfr := sup_DFD H h hh1 hm1 hyT hyT' hxT hF hΛm hβ0 hβ1 hsuppT hbdT hmodT b κ b' ν
  rw [hscy, hscy'] at hfr
  have hK0 := nonneg_of_le_mul_exp (hs_nonneg _) hfr (Real.exp_pos _)
  refine hfr.trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) hK0)
  exact neg_le_neg (mul_le_mul_of_nonneg_left (dF_cube_ge hM hR hme heM hq (le_refl 0 |>.trans (by norm_num)) y y')
    (by positivity))
/-- **`lem:walk-units`(iii), `|E𝒟'λ(x)|` on the given sequence**, `E = K'(h_□)G'_□h_□`. -/
theorem units_iii_EDp_S [NeZero N] (hM3 : 3 ≤ S.mM) (U : Config N (SequenceAverages.N0 S))
    (B : Fin 4 → Site (SequenceAverages.N0 S) → Mat) (u : Site (SequenceAverages.N0 S) → GLN)
    (hu : ∀ x, ((u x : GLN) : Mat) ∈ Matrix.unitaryGroup (Fin N) ℂ) {α₁ η δ : ℝ}
    (H : ScalarHyp (cubeT hM hR hq hme heM) (truncD (cubeT hM hR hq hme heM) (cubeD (S := S) hM hR hq hme heM) B) α₁
      (Wf (cubeT hM hR hq hme heM) (cfgX (truncD (cubeT hM hR hq hme heM) (cubeD (S := S) hM hR hq hme heM) B))) η
      (cubeD (S := S) hM hR hq hme heM) δ)
    (hGp : Gp' (cubeT hM hR hq hme heM).toDomSeq U (Wf (cubeT hM hR hq hme heM) U) (cubeD (S := S) hM hR hq hme heM) =
      SFCov.AdL0 (cubeT hM hR hq hme heM) u *
        Gp' (cubeT hM hR hq hme heM).toDomSeq (cfgX (truncD (cubeT hM hR hq hme heM) (cubeD (S := S) hM hR hq hme heM) B))
          (Wf (cubeT hM hR hq hme heM) (cfgX (truncD (cubeT hM hR hq hme heM) (cubeD (S := S) hM hR hq hme heM) B)))
          (cubeD (S := S) hM hR hq hme heM) * SFCov.AdL0 (cubeT hM hR hq hme heM) (fun x => (u x)⁻¹))
    (hDl : piD (N := N) (n := SequenceAverages.N0 (cubeT hM hR hq hme heM)) (cubeD (S := S) hM hR hq hme heM) *
        DeltaS (cubeT hM hR hq hme heM).toDomSeq U (Wf (cubeT hM hR hq hme heM) U) =
      piD (N := N) (n := SequenceAverages.N0 (cubeT hM hR hq hme heM)) (cubeD (S := S) hM hR hq hme heM) *
        DeltaS (cubeT hM hR hq hme heM).toDomSeq
          ((cfgX (truncD (cubeT hM hR hq hme heM) (cubeD (S := S) hM hR hq hme heM) B)).gauge u)
          (Wf (cubeT hM hR hq hme heM) ((cfgX (truncD (cubeT hM hR hq hme heM) (cubeD (S := S) hM hR hq hme heM) B)).gauge u)))
    (hDg : DeltaS (cubeT hM hR hq hme heM).toDomSeq
          ((cfgX (truncD (cubeT hM hR hq hme heM) (cubeD (S := S) hM hR hq hme heM) B)).gauge u)
          (Wf (cubeT hM hR hq hme heM) ((cfgX (truncD (cubeT hM hR hq hme heM) (cubeD (S := S) hM hR hq hme heM) B)).gauge u)) *
        SFCov.AdL0 (cubeT hM hR hq hme heM) u =
      SFCov.AdL0 (cubeT hM hR hq hme heM) u *
        DeltaS (cubeT hM hR hq hme heM).toDomSeq (cfgX (truncD (cubeT hM hR hq hme heM) (cubeD (S := S) hM hR hq hme heM) B))
          (Wf (cubeT hM hR hq hme heM) (cfgX (truncD (cubeT hM hR hq hme heM) (cubeD (S := S) hM hR hq hme heM) B))))
    (hbond : ∀ μ z, z ∈ nearD (cubeT hM hR hq hme heM) (cubeD (S := S) hM hR hq hme heM) →
      U μ z = (cfgX (truncD (cubeT hM hR hq hme heM) (cubeD (S := S) hM hR hq hme heM) B)).gauge u μ z)
    {C1 C2 : ℝ} (hC10 : 0 ≤ C1) (hC1 : ∀ x y, |prof x - prof y| ≤ C1 * |x - y|) (hC20 : 0 ≤ C2)
    (hC2 : ∀ x a b, |prof (x + a + b) - prof (x + a) - prof (x + b) + prof x| ≤ C2 * (|a| * |b|))
    {y : Site (SequenceAverages.N0 S)} (hy : y ∈ ptsQ hM hR (q := q)) {x : Site (SequenceAverages.N0 S)}
    (hx : bc S.toDomSeq x = y) {y' : Site (SequenceAverages.N0 S)} (hy' : y' ∈ ptsQt hM hR (q := q))
    {lam : Site (SequenceAverages.N0 S) → Mat} {F Hl β : ℝ} (hF : 0 ≤ F) (hHl0 : 0 ≤ Hl) (hβ0 : 0 < β)
    (hβ1 : β ≤ 1 / 2)
    (hsupp : ∀ x', (S.L : ℝ) ^ (S.toDomSeq).sc y' ≤ (Blocks.dinf x' y' : ℝ) → lam x' = 0)
    (hbd : ∀ x', ‖lam x'‖ ≤ F)
    (hHl : Transports.holderNorm S.L ((S.toDomSeq).sc y') U β (fun (_ : Unit) => lam) ≤ Hl)
    (b' : Bool) (ν : Fin 4) :
    ‖commE S.toDomSeq U (Wf S U) (hW S hM hR q) x
        (Gp' (cubeT hM hR hq hme heM).toDomSeq U (Wf (cubeT hM hR hq hme heM) U) (cubeD (S := S) hM hR hq hme heM)
          (hmul (hW S hM hR q) (Dd b' U ν lam)))‖ ≤
      (4 * (2 * mh1 hM hR (q := q) C1 * (Real.sqrt N *
          (KDV1 (cubeT hM hR hq hme heM) N δ α₁ β F
              (Hl + 12 * (cubeT hM hR hq hme heM).L * α₁ * F +
                mh1 hM hR (q := q) C1 * ((cubeT hM hR hq hme heM).L : ℝ) ^ (S.toDomSeq).sc y' * F) +
            2 * (cubeT hM hR hq hme heM).L * Real.exp (7 / 8 * δ * ((cubeT hM hR hq hme heM).L + 4)) *
              Cg (cubeT hM hR hq hme heM) δ (Csc (cubeT hM hR hq hme heM) N)
                (4 * N * ((cubeT hM hR hq hme heM).L : ℝ) ^ 4) α₁ *
              ((cubeT hM hR hq hme heM).L : ℝ) ^ (S.toDomSeq).sc y * NSf (cubeT hM hR hq hme heM) δ *
                (mh1 hM hR (q := q) C1 * (2 * F)))) +
        mh2 hM hR (q := q) C1 C2 * (Real.sqrt N *
          (Cv (cubeT hM hR hq hme heM) δ (Csc (cubeT hM hR hq hme heM) N)
              (4 * N * ((cubeT hM hR hq hme heM).L : ℝ) ^ 4) *
              ((cubeT hM hR hq hme heM).L : ℝ) ^ (S.toDomSeq).sc y * NSf (cubeT hM hR hq hme heM) δ * (2 * F) +
            Cv (cubeT hM hR hq hme heM) δ (Csc (cubeT hM hR hq hme heM) N)
              (4 * N * ((cubeT hM hR hq hme heM).L : ℝ) ^ 4) *
              ((cubeT hM hR hq hme heM).L : ℝ) ^ (2 * (S.toDomSeq).sc y) * NSf (cubeT hM hR hq hme heM) δ *
                (mh1 hM hR (q := q) C1 * (2 * F))))) +
      (((cubeT hM hR hq hme heM).L : ℝ) ^ (2 * (S.toDomSeq).sc y))⁻¹ *
        ((776 * max C1 3 * S.L + 3) / (WalkBridge.toScales S hM hR).s q.1 *
            ((S.L : ℝ) ^ (S.toDomSeq).sc y * eta S.L S.k) *
          (Real.sqrt N * ((2 * Real.sqrt N) * ((2 * Real.sqrt N) *
            (Cv (cubeT hM hR hq hme heM) δ (Csc (cubeT hM hR hq hme heM) N)
                (4 * N * ((cubeT hM hR hq hme heM).L : ℝ) ^ 4) *
                ((cubeT hM hR hq hme heM).L : ℝ) ^ (S.toDomSeq).sc y * NSf (cubeT hM hR hq hme heM) δ * (2 * F) +
              Cv (cubeT hM hR hq hme heM) δ (Csc (cubeT hM hR hq hme heM) N)
                (4 * N * ((cubeT hM hR hq hme heM).L : ℝ) ^ 4) *
                ((cubeT hM hR hq hme heM).L : ℝ) ^ (2 * (S.toDomSeq).sc y) * NSf (cubeT hM hR hq hme heM) δ *
                  (mh1 hM hR (q := q) C1 * (2 * F)))))))) *
        Real.exp (-(7 / 8 * δ * S.dF y y')) := by
  classical
  set T := cubeT hM hR hq hme heM with hT
  set D := cubeLoc hM hR hme heM (r := 0) hq
  set ΩD := cubeD (S := S) hM hR hq hme heM
  set X := truncD T ΩD B
  set V := cfgX X
  set h := hW S hM hR q
  set m1 := mh1 hM hR (q := q) C1
  have hδ := H.hδ0
  have hα0 := H.hα0
  have hN : 0 < N := Nat.pos_of_ne_zero (NeZero.ne N)
  have hL1 : (1 : ℝ) ≤ S.L := by exact_mod_cast (show 1 ≤ S.L by have := S.three_le_L; omega)
  have hh1 : ∀ z, |h z| ≤ 1 := hW_abs_le hM hR hq
  have hm1 : ∀ μ z, |h (z + unit _ μ) - h z| ≤ m1 ∧ |h (z - unit _ μ) - h z| ≤ m1 := fun μ z =>
    hW_first hM hR hC10 hC1 q z μ
  have hhD : ∀ z, h z ≠ 0 → z ∈ ΩD := fun z hz => hW_mem_cubeD hM hR hq hme heM hz
  have hxD : x ∈ ΩD := ptsQ_mem_cubeD hM hR hq hme heM hM3 hy hx
  obtain ⟨hyT, hscy⟩ := ptsQ_T hM hR hq hme heM hM3 hy
  obtain ⟨hyT', hscy'⟩ := ptsQt_T hM hR hq hme heM hM3 hy'
  have hWc := isWalkCube_of_InD hM hR hq
  have hsMp := sM_pos (S := S) q.1
  have heta := eta_pos (k := S.k) S.Lpos
  have hscx : T.toDomSeq.sc x = S.toDomSeq.sc x :=
    sc_local_eq D fun n => agree hR hme heM (le_refl 0 |>.trans (by norm_num)) hWc
      x ((near_of_ptsQ hM hR hq hM3 hy hx).trans (by push_cast; linarith)) n
  have hbcT : bc T.toDomSeq x = y := by
    have : bc T.toDomSeq x = bc S.toDomSeq x := by unfold bc; rw [hscx]; rfl
    rw [this, hx]
  have hxT : x ∈ Blk T.toDomSeq (T.toDomSeq.sc y) y := by
    have := mem_blk_bc T x
    rwa [hbcT] at this
  -- the factor in the frame of the local sequence
  set lam' := SFCov.AdL0 T (fun z => (u z)⁻¹) lam with hlam'
  refine (factor_U D ΩD U V u hu hGp hDl hDg h hscx hxD (Dd b' U ν lam)).trans_le ?_
  have hA : SFCov.AdL0 D.toSeqDom (fun x => (u x)⁻¹) (hmul h (Dd b' U ν lam)) = hmul h (Dd b' V ν lam') :=
    hmulDd_gauge ΩD U V u hbond h hhD b' ν lam
  have hA' := congrArg (fun w : Site (SequenceAverages.N0 S) → Mat => ‖commE D.toSeqDom.toDomSeq V (Wf D.toSeqDom V) h x
    (Gp' D.toSeqDom.toDomSeq V (Wf D.toSeqDom V) ΩD w)‖) hA
  refine (le_of_eq hA').trans ?_
  -- the argument in the frame
  have hAd0 : ∀ (W' : GLN), Ad W' (0 : Mat) = 0 := fun W' => by simpa using Ad_smul W' (0 : ℂ) (0 : Mat)
  have hsuppT : ∀ x', (T.L : ℝ) ^ T.toDomSeq.sc y' ≤ (Blocks.dinf x' y' : ℝ) → lam' x' = 0 := fun x' hx' => by
    rw [hscy'] at hx'
    show Ad (u x')⁻¹ (lam x') = 0
    rw [hsupp x' hx', hAd0]
  have hbdT : ∀ x', hs (lam' x') ≤ F := fun x' => by
    show hs (Ad (u x')⁻¹ (lam x')) ≤ F
    have e := hs_Ad_unitary (hu x') (Ad (u x')⁻¹ (lam x'))
    rw [← Ad_mul, mul_inv_cancel, Ad_one] at e
    rw [← e]
    exact (hs_le_opNorm hN _).trans (hbd x')
  -- the modulus of the argument
  have hα32 : 32 * T.L * α₁ ≤ 1 := by
    have h64 := H.hα
    have : 32 * (T.L : ℝ) * α₁ ≤ 64 * (T.L : ℝ) ^ 2 * α₁ := by
      have hL1' : (1 : ℝ) ≤ T.L := hL1
      nlinarith [mul_nonneg hα0 (by linarith : (0 : ℝ) ≤ T.L)]
    linarith
  have hRM3 : 3 * (T.L : ℝ) ≤ ((T.R * T.L ^ T.mM : ℕ) : ℝ) := by
    have h8 := H.hRM8
    have hL1' : (1 : ℝ) ≤ T.L := hL1
    nlinarith
  have hi : (S.toDomSeq).sc y' ≤ T.k := hscy' ▸ (T.toDomSeq).sc_le y'
  have hsupp' : ∀ x', lam x' ≠ 0 → (Blocks.dinf x' y' : ℝ) < (S.L : ℝ) ^ (S.toDomSeq).sc y' := fun x' hx => by
    by_contra hc; push_neg at hc; exact hx (hsupp x' hc)
  have hnear : ∀ p, (Blocks.dinf p y' : ℝ) ≤ 3 * (S.L : ℝ) ^ (S.toDomSeq).sc y' → p ∈ nearD T ΩD := fun p hp =>
    mem_nearD_of_mem (ptsQt_cubeD hM hR hq hme heM hM3 hy' hp)
  have hpairs : ∀ x0 x1 (γ : List (Bond (SequenceAverages.N0 T))), x0 ≠ x1 →
      Blocks.d1 x0 x1 ≤ T.L ^ (S.toDomSeq).sc y' → Transports.IsShortest x0 x1 γ → lam x1 ≠ 0 →
        (∀ bd ∈ γ, U.val bd = ((cfgX X).gauge u).val bd) ∧
          ∃ z, T.ef z ∈ T.Ω ((S.toDomSeq).sc y') ∧ Blocks.dinf x1 z ≤ T.L ^ (S.toDomSeq).sc y' := by
    intro x0 x1 γ hne hd hγ hfx
    have hx'y := hsupp' x1 hfx
    have hdR : (Blocks.d1 x0 x1 : ℝ) ≤ (S.L : ℝ) ^ (S.toDomSeq).sc y' := by exact_mod_cast hd
    have hbtw := Transports.between_of_shortest hγ
    have hp : ∀ p, Blocks.d1 x0 p + Blocks.d1 p x1 = Blocks.d1 x0 x1 → p ∈ nearD T ΩD := fun p hp => by
      have h1 : (@Blocks.d1 (SequenceAverages.N0 S) p x1 : ℝ) ≤ @Blocks.d1 (SequenceAverages.N0 S) x0 x1 := by
        exact_mod_cast (show Blocks.d1 p x1 ≤ Blocks.d1 x0 x1 by omega)
      have t1 : (@Blocks.dinf (SequenceAverages.N0 S) p y' : ℝ) ≤
          @Blocks.dinf (SequenceAverages.N0 S) p x1 + @Blocks.dinf (SequenceAverages.N0 S) x1 y' := by
        exact_mod_cast Blocks.dinf_triangle p x1 y'
      have t2 : (@Blocks.dinf (SequenceAverages.N0 S) p x1 : ℝ) ≤ @Blocks.d1 (SequenceAverages.N0 S) p x1 := by
        exact_mod_cast Blocks.dinf_le_d1 p x1
      have hdR' : (@Blocks.d1 (SequenceAverages.N0 S) x0 x1 : ℝ) ≤ (S.L : ℝ) ^ (S.toDomSeq).sc y' := hdR
      exact hnear p (by linarith)
    refine ⟨fun bd hbd => val_gauge_of_near U V u (nearD T ΩD) hbond bd (hp _ (hbtw bd hbd).1)
      (hp _ (hbtw bd hbd).2), y', hscy' ▸ T.ef_mem_sc y', ?_⟩
    have : (Blocks.dinf x1 y' : ℝ) ≤ (S.L : ℝ) ^ (S.toDomSeq).sc y' := hx'y.le
    exact_mod_cast this
  have hcmp := Transports.holderNorm_cmp_end2 T H.hX hα0 hα32 hRM3 hi U u hu hβ0.le (by linarith) lam hbd hpairs
  have hH2 : Transports.holderNorm T.L ((S.toDomSeq).sc y')
      ((SmallPlaquettes.triv : Config N (SequenceAverages.N0 T)).gauge u) β (fun (_ : Unit) => lam) ≤
      Hl + 12 * T.L * α₁ * F := hcmp.trans (add_le_add hHl le_rfl)
  have hmodT : ∀ (a c : Site (SequenceAverages.N0 T)), (Blocks.d1 a c : ℝ) ≤ (T.L : ℝ) ^ T.toDomSeq.sc y' →
      hs (lam' a - lam' c) ≤ (Hl + 12 * T.L * α₁ * F) * ((Blocks.d1 a c : ℝ) / (T.L : ℝ) ^ T.toDomSeq.sc y') ^ β :=
    fun a c hac => by
      rw [hscy'] at hac ⊢
      have hac' : Blocks.d1 a c ≤ T.L ^ (S.toDomSeq).sc y' := by exact_mod_cast hac
      exact Transports.mod_of_holder hN u hu lam hH2 a c hac'
  -- the bounds of `h_□` at `x` and in its block
  have hs0 := (WalkBridge.toScales S hM hR).s_pos q.1
  have hC3 : (0 : ℝ) ≤ max C1 3 := le_max_of_le_right (by norm_num)
  have hL0 : (0 : ℝ) < S.L := by exact_mod_cast S.Lpos
  have hm3p : 0 ≤ (776 * max C1 3 * S.L + 3) / (WalkBridge.toScales S hM hR).s q.1 *
      ((S.L : ℝ) ^ (S.toDomSeq).sc y * eta S.L S.k) := by positivity
  have hm2 : ∀ μ', |h (x + unit _ μ') + h (x - unit _ μ') - 2 * h x| ≤ mh2 hM hR (q := q) C1 C2 := fun μ' =>
    hW_second hM hR hC10 hC1 hC20 hC2 q x μ'
  have hm3 : ∀ x' ∈ Blk T.toDomSeq (T.toDomSeq.sc y) y, |h x - h x'| ≤
      (776 * max C1 3 * S.L + 3) / (WalkBridge.toScales S hM hR).s q.1 *
        ((S.L : ℝ) ^ (S.toDomSeq).sc y * eta S.L S.k) := by
    intro x' hx'
    refine (hW_lip S hM hR hC10 hC1 q x x').trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
    refine mul_le_mul_of_nonneg_right ?_ heta.le
    have d1 := dinf_le_half T hxT
    have d2 := dinf_le_half T hx'
    have ht := Blocks.dinf_triangle x y x'
    rw [Blocks.dinf_comm y x'] at ht
    have hh : (2 * Blocks.half S.L (T.toDomSeq.sc y) + 1 : ℝ) = (S.L : ℝ) ^ (S.toDomSeq).sc y := by
      rw [← hscy]; exact_mod_cast Blocks.two_half_add_one S.L_odd _
    have e1 : (Blocks.dinf x x' : ℝ) ≤ Blocks.dinf x y + Blocks.dinf x' y := by exact_mod_cast ht
    have e2 : (Blocks.dinf x y : ℝ) ≤ Blocks.half S.L (T.toDomSeq.sc y) := by exact_mod_cast d1
    have e3 : (Blocks.dinf x' y : ℝ) ≤ Blocks.half S.L (T.toDomSeq.sc y) := by exact_mod_cast d2
    linarith
  -- the frame bound
  have hΛm : 0 ≤ Hl + 12 * T.L * α₁ * F := by positivity
  have hfr := sup_EDp H h hh1 hm1 hm3p hyT hyT' hxT hm2 hm3 hF hΛm hβ0 hβ1 hsuppT hbdT hmodT b' ν
  rw [hscy, hscy'] at hfr
  have hK0 := nonneg_of_le_mul_exp (norm_nonneg _) hfr (Real.exp_pos _)
  refine hfr.trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) hK0)
  exact neg_le_neg (mul_le_mul_of_nonneg_left (dF_cube_ge hM hR hme heM hq (le_refl 0 |>.trans (by norm_num)) y y')
    (by positivity))

end WalkLocal
end CoreLean

end
