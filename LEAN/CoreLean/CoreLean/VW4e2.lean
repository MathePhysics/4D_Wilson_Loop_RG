module

public import CoreLean.GWC2
public import CoreLean.GD14
public import CoreLean.VW4e1

@[expose] public section

/-! # `lem:vertex-walks`(ii): the family is an expansion of `𝔰_A`

BALABAN_CORE.tex, proof of `lem:vertex-walks`(ii) (l. 10215): at an admissible quadruple on `T^{(0)}` the families of the
factors are expansions of `λ_A`, of the sums of the terms of one cube, of `G' = a₀²G_lat` (the transposed walks), of
`a₀G_latD^*_μ = G'D^*_μ` in the units of the scalar walks (`DbwL = D^*_{𝐔,μ}` with `a = 1`, `= a₀D^*_{𝐔,μ}`), of
`G_latΔ_𝐔` with `a = 1` (`= G'Δ_𝐔`), and of `P`; the product family is then an expansion of
`vwiiOp(…) = (i[K, λ_A], ψ_s, ½m̃(λ_A))`. The `0`-form: with `π` commuting with `D^*_μ` and `Δ_𝐔` at configurations in
`G^c` (`pi_Dbw`, `pi_Lap`) and `πw = w` for `w = [ψ, λ_A]`, the second and third groups sum to
`Y = G_aπ(½k + Δ_𝐔(-(i/2)w))` and the fourth to `-PY`, so that `psi_expansion` applies.
* `proj_sub'`, `piL_fixed`, `pi_Dbw`, `pi_Dfw`, `pi_Lap`, `vwiiG23`, `vwiiOp_eq`, `vwii_identity`. -/

open scoped Matrix.Norms.L2Operator
open Complex

noncomputable section

open Classical

namespace CoreLean
namespace WalkFamilies

open Lattices SeqDom SequenceAverages WalkBridge WalkLocal PartitionUnity SmallFieldDecay CompressedInverse
open SequenceOperators ConcretePairing SFBounds PairConcrete SmallFieldBlocks SequenceSymmetry BlockFormDirichlet

variable {N : ℕ} [NeZero N] {S : SeqDom} {ΩD : Set (Tor (ellT S.L S.mT))}

local notation "Fine" => Site (SequenceAverages.N0 S)
local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "F0" => Site (SequenceAverages.N0 S) → Matrix (Fin N) (Fin N) ℂ
local notation "F1" => Form1 N (SequenceAverages.N0 S)
local notation "E3" => Form2 N (SequenceAverages.N0 S) × Form0 N (SequenceAverages.N0 S) × Form1 N (SequenceAverages.N0 S)
local notation "DD" => S.ef ⁻¹' ΩD

variable {G : GaugeGroup N} (hG : G.LieInput)

lemma proj_sub' (X Y : Mat) : piProj hG (X - Y) = piProj hG X - piProj hG Y := by
  rw [sub_eq_add_neg, proj_add, show -Y = (-1 : ℂ) • Y by simp, proj_smul]
  simp [sub_eq_add_neg]

/-- A function fixed by the projection to a set is fixed by `π`. -/
lemma piL_fixed {D : Set Fine} {w : F0} (hw : piF0 hG D w = w) : piL hG S w = w := by
  funext x
  rw [piL_apply]
  by_cases hx : x ∈ D
  · exact (Set.indicator_of_mem hx fun x => piProj hG (w x)).symm.trans (congrFun hw x)
  · have h0 : w x = 0 := (congrFun hw x).symm.trans (Set.indicator_of_notMem hx fun x => piProj hG (w x))
    rw [h0]
    exact RelativeAverage.piProj_self hG (GaugeGroup.lieCSubmodule hG).zero_mem

/-- **`πD^*_μ = D^*_μπ`** at a configuration in `G^c`. -/
lemma pi_Dbw (a : ℂ) (U : Config N (SequenceAverages.N0 S)) (hU : ∀ μ x, U μ x ∈ G.complexified) (μ : Fin 4)
    (v : F0) : piL hG S (Dbw a U μ v) = Dbw a U μ (piL hG S v) := by
  funext x
  rw [piL_apply]
  have hW : U.val ⟨x, μ, false⟩ ∈ G.complexified := by
    change (U μ (x - unit _ μ))⁻¹ ∈ G.complexified
    exact G.complexified.inv_mem (hU μ _)
  change piProj hG (a⁻¹ • (Ad (U.val ⟨x, μ, false⟩) (v (x - unit _ μ)) - v x)) =
    a⁻¹ • (Ad (U.val ⟨x, μ, false⟩) (piL hG S v (x - unit _ μ)) - piL hG S v x)
  rw [proj_smul, proj_sub', proj_Ad hG hW, piL_apply, piL_apply]

/-- **`πD_μ = D_μπ`** at a configuration in `G^c`. -/
lemma pi_Dfw (a : ℂ) (U : Config N (SequenceAverages.N0 S)) (hU : ∀ μ x, U μ x ∈ G.complexified) (μ : Fin 4)
    (v : F0) : piL hG S (Dfw a U μ v) = Dfw a U μ (piL hG S v) := by
  funext x
  rw [piL_apply]
  change piProj hG (a⁻¹ • (Ad (U μ x) (v (x + unit _ μ)) - v x)) =
    a⁻¹ • (Ad (U μ x) (piL hG S v (x + unit _ μ)) - piL hG S v x)
  rw [proj_smul, proj_sub', proj_Ad hG (hU μ x), piL_apply, piL_apply]

/-- **`πΔ_𝐔 = Δ_𝐔π`** at a configuration in `G^c`. -/
lemma pi_Lap (a : ℂ) (U : Config N (SequenceAverages.N0 S)) (hU : ∀ μ x, U μ x ∈ G.complexified) (v : F0) :
    piL hG S (Lap a U v) = Lap a U (piL hG S v) := by
  funext x
  rw [piL_apply]
  change piProj hG (∑ μ, Dbw a U μ (Dfw a U μ v) x) = ∑ μ, Dbw a U μ (Dfw a U μ (piL hG S v)) x
  have hsum : ∀ (s : Finset (Fin 4)) (f : Fin 4 → Mat), piProj hG (∑ μ ∈ s, f μ) = ∑ μ ∈ s, piProj hG (f μ) := by
    intro s f
    induction s using Finset.induction_on with
    | empty =>
      simp only [Finset.sum_empty]
      simpa using proj_smul hG 0 (0 : Mat)
    | insert j s hj ih => rw [Finset.sum_insert hj, Finset.sum_insert hj, proj_add, ih]
  rw [hsum]
  refine Finset.sum_congr rfl fun μ _ => ?_
  rw [← pi_Dfw hG a U hU μ v, ← pi_Dbw hG a U hU μ, piL_apply]

lemma Ds1_sum (a : ℂ) (U : Config N (SequenceAverages.N0 S)) (k : F1) : Ds1 a U k = ∑ μ, Dbw a U μ (k μ) := by
  funext x
  simp [Ds1, Finset.sum_apply]

/-- The second and third groups of `vwiiOp`. -/
def vwiiG23 (c3 c4 : ℂ) (Λ : F1 →L[ℂ] F0) (No : F0 →L[ℂ] E3) (L0L : F0 →L[ℂ] F0)
    (LmuL : Fin 4 → F0 →L[ℂ] F0) (L0A : F1 →L[ℂ] F0) (LmuA : Fin 4 → F1 →L[ℂ] F0) (T2 : F0 →L[ℂ] E3)
    (T3 : Fin 4 → F0 →L[ℂ] E3) (T4 : E3 →L[ℂ] E3) : F1 →L[ℂ] E3 :=
  let lam' := (ContinuousLinearMap.id ℂ F0).comp Λ
  let g2b := fun μ : Fin 4 => ((c3 • ContinuousLinearMap.id ℂ E3).comp (T3 μ)).comp ((piL hG S).comp ((LmuL μ).comp Λ))
  let g3b := fun μ : Fin 4 => ((c3 • ContinuousLinearMap.id ℂ E3).comp (T3 μ)).comp ((piL hG S).comp (LmuA μ))
  ((T2.comp ((piL hG S).comp (L0L.comp Λ)) + (g2b 0 + (g2b 1 + (g2b 2 + g2b 3)))) +
      ((c4 • ContinuousLinearMap.id ℂ E3).comp T4).comp (No.comp lam')) +
    (T2.comp ((piL hG S).comp L0A) + (g3b 0 + (g3b 1 + (g3b 2 + g3b 3))))

lemma vwiiOp_eq (c3 c4 : ℂ) (Λ : F1 →L[ℂ] F0) (Mo No : F0 →L[ℂ] E3) (L0L : F0 →L[ℂ] F0)
    (LmuL : Fin 4 → F0 →L[ℂ] F0) (L0A : F1 →L[ℂ] F0) (LmuA : Fin 4 → F1 →L[ℂ] F0) (T2 : F0 →L[ℂ] E3)
    (T3 : Fin 4 → F0 →L[ℂ] E3) (T4 : E3 →L[ℂ] E3) (Po : F0 →L[ℂ] F0) (Co : F0 →L[ℂ] E3) (Sd : E3 →L[ℂ] F0) :
    vwiiOp hG c3 c4 Λ Mo No L0L LmuL L0A LmuA T2 T3 T4 Po Co Sd =
      Mo.comp ((ContinuousLinearMap.id ℂ F0).comp Λ) +
        (vwiiG23 hG c3 c4 Λ No L0L LmuL L0A LmuA T2 T3 T4 + (-ContinuousLinearMap.id ℂ E3).comp
          (Co.comp (Po.comp (Sd.comp (vwiiG23 hG c3 c4 Λ No L0L LmuL L0A LmuA T2 T3 T4))))) := rfl

theorem vwiiG23_apply (Φ : Quad S N) (hUc : ∀ μ x, Φ.U μ x ∈ G.complexified)
    (hWS : ∀ y ∈ detB S.toDomSeq, ∀ x ∈ Blk S.toDomSeq ((S.toDomSeq).sc y) y, Wf S Φ.U y x ∈ G.complexified)
    (hΔ : IsUnit (CompressedInverse.ckern (piD DD) (DeltaS S.toDomSeq Φ.U (Wf S Φ.U)))) (hψ : ∀ x, Φ.ψ x ∈ G.lieC)
    {Λ : F1 →L[ℂ] F0} {No : F0 →L[ℂ] E3} {L0L : F0 →L[ℂ] F0} {LmuL : Fin 4 → F0 →L[ℂ] F0} {L0A : F1 →L[ℂ] F0}
    {LmuA : Fin 4 → F1 →L[ℂ] F0} {T2 : F0 →L[ℂ] E3} {T3 : Fin 4 → F0 →L[ℂ] E3} {T4 : E3 →L[ℂ] E3}
    (hΛ : ∀ A, Λ A = lamD hG DD Φ A) (hNo : ∀ l, (∀ x, S.ef x ∉ ΩD → l x = 0) → No l = NfullL Φ (-(I / 2)) l)
    (hL0L : ∀ l, (∀ x, S.ef x ∉ ΩD → l x = 0) → L0L l = k0VL Φ (0, l)) (hLmuL : ∀ μ l, (∀ x, S.ef x ∉ ΩD → l x = 0) → LmuL μ l = kVL Φ μ (0, l))
    (hL0A : ∀ A, (∀ ν x, S.ef x ∉ ΩD → A ν x = 0) → L0A A = k0VL Φ (A, 0)) (hLmuA : ∀ μ A, (∀ ν x, S.ef x ∉ ΩD → A ν x = 0) → LmuA μ A = kVL Φ μ (A, 0))
    (hT2 : ∀ f, T2 f = (0, Gaop ΩD Φ.U f, 0))
    (hT3 : ∀ μ f, T3 μ f = (0, aC S • Gp' S.toDomSeq Φ.U (Wf S Φ.U) DD (Dbw 1 Φ.U μ f), 0))
    (hT4 : ∀ s, T4 s = (0, Gp' S.toDomSeq Φ.U (Wf S Φ.U) DD (Lap 1 Φ.U s.2.1), 0)) (A : F1)
    (hA : ∀ ν x, S.ef x ∉ ΩD → A ν x = 0) :
    let lam := lamD hG DD Φ A
    let w : F0 := fun x => brk (Φ.ψ x) (lam x)
    let kk := k0V (aC S) Φ.U A lam Φ.K Φ.ψ Φ.p + Ds1L (aC S) Φ.U (kV (aC S) Φ.U A lam Φ.K Φ.ψ Φ.p)
    vwiiG23 hG 1 1 Λ No L0L LmuL L0A LmuA T2 T3 T4 A =
      (0, Gaop ΩD Φ.U (piF0 hG Set.univ ((1 / 2 : ℂ) • kk + Lap (aC S) Φ.U ((-(I / 2)) • w))), 0) := by
  intro lam w kk
  have hls := dirichletGaugeFunction_supported hG (quadData DD Φ) A
  have hl : ∀ x, S.ef x ∉ ΩD → lamD hG DD Φ A x = 0 := zero_off_of_piF0 hG hls
  simp only [vwiiG23, ContinuousLinearMap.add_apply, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.id_apply, one_smul, hΛ, hNo _ hl, hL0L _ hl, fun μ => hLmuL μ _ hl, hL0A A hA,
    fun μ => hLmuA μ A hA, hT2, hT3, hT4]
  refine Prod.ext (by simp) (Prod.ext ?_ (by simp))
  simp only [Prod.snd_add, Prod.fst_add]
  set Gq := Gp' S.toDomSeq Φ.U (Wf S Φ.U) DD with hGq
  set a := aC S with ha
  have ha0 : a ≠ 0 := aC_ne S
  have hGa : ∀ v, Gaop ΩD Φ.U v = (a ^ 2) • Gq v := fun v => rfl
  have hDb : ∀ μ (f : F0), Dbw 1 Φ.U μ f = DbwL S Φ.U μ f := fun μ f =>
    funext fun x => (DbwL_apply S Φ.U μ f x).symm
  have hk0 : k0V a Φ.U A lam Φ.K Φ.ψ Φ.p = k0V a Φ.U A 0 Φ.K Φ.ψ Φ.p + k0V a Φ.U 0 lam Φ.K Φ.ψ Φ.p := by
    funext x
    simpa using k0V_add a Φ.U Φ.K Φ.ψ Φ.p A 0 0 lam x
  have hkV : ∀ μ, kV a Φ.U A lam Φ.K Φ.ψ Φ.p μ = kV a Φ.U A 0 Φ.K Φ.ψ Φ.p μ + kV a Φ.U 0 lam Φ.K Φ.ψ Φ.p μ := by
    intro μ
    funext x
    simpa using kV_add a Φ.U Φ.K Φ.ψ Φ.p A 0 0 lam μ x
  have hπw : piL hG S ((-(I / 2)) • w) = (-(I / 2)) • w := by
    rw [map_smul]
    congr 1
    exact piL_fixed hG (brk_fixed hG DD Φ.ψ lam hls hψ)
  have hlap : (a ^ 2) • piL hG S (Lap a Φ.U ((-(I / 2)) • w)) = Lap 1 Φ.U ((-(I / 2)) • w) := by
    rw [pi_Lap hG _ _ hUc, hπw]
    funext x
    rw [Pi.smul_apply, Lap_scale' S, smul_smul, mul_inv_cancel₀ (pow_ne_zero 2 ha0), one_smul]
  have hds : ∀ μ (f : F0), (a ^ 2) • piL hG S (Dbw a Φ.U μ f) = a • DbwL S Φ.U μ (piL hG S f) := by
    intro μ f
    rw [pi_Dbw hG _ _ hUc, Dbw_scale, smul_smul, ← hDb]
    congr 1
    field_simp
  have hDs : ∀ k : F1, (a ^ 2) • piL hG S (Ds1 a Φ.U k) = a • ∑ μ, DbwL S Φ.U μ (piL hG S (k μ)) := by
    intro k
    rw [Ds1_sum, map_sum, Finset.smul_sum, Finset.smul_sum]
    exact Finset.sum_congr rfl fun μ _ => hds μ (k μ)
  have hR : (a ^ 2) • piF0 hG Set.univ ((1 / 2 : ℂ) • kk + Lap a Φ.U ((-(I / 2)) • w)) =
      (1 / 2 : ℂ) • ((a ^ 2) • piL hG S (k0V a Φ.U A lam Φ.K Φ.ψ Φ.p)) +
        (1 / 2 : ℂ) • ((a ^ 2) • piL hG S (Ds1 a Φ.U (kV a Φ.U A lam Φ.K Φ.ψ Φ.p))) +
        (a ^ 2) • piL hG S (Lap a Φ.U ((-(I / 2)) • w)) := by
    change (a ^ 2) • piL hG S _ = _
    simp only [kk, Ds1L_apply, map_add, map_smul]
    module
  conv_rhs => rw [hGa, ← map_smul, hR, hlap, hDs, hk0]
  simp only [hkV, hGa, hDb, k0VL, kVL, NfullL, LinearMap.coe_mk, AddHom.coe_mk, map_add, map_smul, map_sum,
    Fin.sum_univ_four, smul_add]
  module

/-- **The product family of (ii) sums to `𝔰_A`**: with the factors replaced by the operators of which their families
are expansions, `vwiiOp(…)A = (i[K, λ_A], ψ_s, ½m̃(λ_A))`, the middle part for `A` which vanishes off `Ω_D`. -/
theorem vwii_identity [Fact (S.IsWide ΩD)] (Φ : Quad S N) (hUc : ∀ μ x, Φ.U μ x ∈ G.complexified)
    (hWS : ∀ y ∈ detB S.toDomSeq, ∀ x ∈ Blk S.toDomSeq ((S.toDomSeq).sc y) y, Wf S Φ.U y x ∈ G.complexified)
    (hΔ : IsUnit (CompressedInverse.ckern (piD DD) (DeltaS S.toDomSeq Φ.U (Wf S Φ.U)))) (hMD : UnitMD S hG (quadData DD Φ)) (hψ : ∀ x, Φ.ψ x ∈ G.lieC)
    {Λ : F1 →L[ℂ] F0} {Mo No : F0 →L[ℂ] E3} {L0L : F0 →L[ℂ] F0} {LmuL : Fin 4 → F0 →L[ℂ] F0}
    {L0A : F1 →L[ℂ] F0} {LmuA : Fin 4 → F1 →L[ℂ] F0} {T2 : F0 →L[ℂ] E3} {T3 : Fin 4 → F0 →L[ℂ] E3}
    {T4 : E3 →L[ℂ] E3} {Po : F0 →L[ℂ] F0} {Co : F0 →L[ℂ] E3} {Sd : E3 →L[ℂ] F0}
    (hΛ : ∀ A, Λ A = lamD hG DD Φ A) (hMo : ∀ l, (∀ x, S.ef x ∉ ΩD → l x = 0) → Mo l = MfullL Φ l) (hNo : ∀ l, (∀ x, S.ef x ∉ ΩD → l x = 0) → No l = NfullL Φ (-(I / 2)) l)
    (hL0L : ∀ l, (∀ x, S.ef x ∉ ΩD → l x = 0) → L0L l = k0VL Φ (0, l)) (hLmuL : ∀ μ l, (∀ x, S.ef x ∉ ΩD → l x = 0) → LmuL μ l = kVL Φ μ (0, l))
    (hL0A : ∀ A, (∀ ν x, S.ef x ∉ ΩD → A ν x = 0) → L0A A = k0VL Φ (A, 0)) (hLmuA : ∀ μ A, (∀ ν x, S.ef x ∉ ΩD → A ν x = 0) → LmuA μ A = kVL Φ μ (A, 0))
    (hT2 : ∀ f, T2 f = (0, Gaop ΩD Φ.U f, 0))
    (hT3 : ∀ μ f, T3 μ f = (0, aC S • Gp' S.toDomSeq Φ.U (Wf S Φ.U) DD (Dbw 1 Φ.U μ f), 0))
    (hT4 : ∀ s, T4 s = (0, Gp' S.toDomSeq Φ.U (Wf S Φ.U) DD (Lap 1 Φ.U s.2.1), 0))
    (hPo : ∀ f, Po f = PsD S hG (fun _ => True) (fun W => LogM (W : Mat)) Φ.U 1 DD f)
    (hCo : ∀ f, (∀ x, S.ef x ∉ ΩD → f x = 0) → Co f = (0, f, 0))
    (hSd : ∀ s, (∀ x, S.ef x ∉ ΩD → s.2.1 x = 0) → Sd s = s.2.1) (A : F1) :
    (vwiiOp hG 1 1 Λ Mo No L0L LmuL L0A LmuA T2 T3 T4 Po Co Sd A).1 =
        (fun μ ν x => I • (Φ.K μ ν x * lamD hG DD Φ A x - lamD hG DD Φ A x * Φ.K μ ν x)) ∧
      (vwiiOp hG 1 1 Λ Mo No L0L LmuL L0A LmuA T2 T3 T4 Po Co Sd A).2.2 =
        (1 / 2 : ℂ) • mTilde (aC S) Φ.U Φ.K Φ.ψ Φ.p Φ.J (lamD hG DD Φ A) ∧
      ((∀ ν x, S.ef x ∉ ΩD → A ν x = 0) →
        (vwiiOp hG 1 1 Λ Mo No L0L LmuL L0A LmuA T2 T3 T4 Po Co Sd A).2.1 =
          landauDivergencePsi hG (quadData DD Φ) Φ.K Φ.ψ Φ.p A) := by
  have hl : ∀ x, S.ef x ∉ ΩD → lamD hG DD Φ A x = 0 :=
    zero_off_of_piF0 hG (dirichletGaugeFunction_supported hG (quadData DD Φ) A)
  have hP : ∀ f x, S.ef x ∉ ΩD → PsD S hG (fun _ => True) (fun W => LogM (W : Mat)) Φ.U 1 DD f x = 0 := fun f x hx =>
    PsD_zero_off hG S Φ.U DD f (show x ∉ DD from hx)
  obtain ⟨s, hs⟩ : ∃ s : E3, s = vwiiG23 hG 1 1 Λ No L0L LmuL L0A LmuA T2 T3 T4 A := ⟨_, rfl⟩
  have hr : vwiiOp hG 1 1 Λ Mo No L0L LmuL L0A LmuA T2 T3 T4 Po Co Sd A =
      MfullL Φ (lamD hG DD Φ A) + (s + -((0 : Form2 N (SequenceAverages.N0 S)),
        PsD S hG (fun _ => True) (fun W => LogM (W : Mat)) Φ.U 1 DD (Sd s), (0 : F1))) := by
    rw [vwiiOp_eq]
    simp only [ContinuousLinearMap.add_apply, ContinuousLinearMap.comp_apply, ContinuousLinearMap.neg_apply,
      ContinuousLinearMap.id_apply, hΛ, hMo _ hl, hPo, ← hs]
    rw [hCo _ (hP _)]
  -- the second and third groups have only a `0`-form part
  have hs0 : s.1 = 0 ∧ s.2.2 = 0 := by
    rw [hs]
    simp only [vwiiG23, ContinuousLinearMap.add_apply, ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply,
      one_smul, hT2, hT3, hT4]
    constructor <;> simp
  refine ⟨?_, ?_, fun hA => ?_⟩
  · rw [hr]
    funext μ ν x
    simp [MfullL, brk, hs0.1]
  · rw [hr]
    simp [MfullL, hs0.2]
  · have hg := vwiiG23_apply hG Φ hUc hWS hΔ hψ hΛ hNo hL0L hLmuL hL0A hLmuA hT2 hT3 hT4 A hA
    have hpsi := psi_expansion hG Φ hUc hWS hΔ hMD hψ A
    simp only at hg hpsi
    have hoff : ∀ v x, S.ef x ∉ ΩD → Gaop ΩD Φ.U v x = 0 := fun v x hx =>
      (congrArg (fun z : Mat => ((SequenceAverages.a0 S : ℝ) : ℂ) ^ 2 • z)
        (Gp'_supp S Φ.U DD v (show x ∉ DD from hx))).trans (smul_zero _)
    rw [hr, hs, hg, hSd _ (hoff _)]
    simp only [MfullL, LinearMap.coe_mk, AddHom.coe_mk, Prod.snd_add, Prod.fst_add, Prod.snd_neg, Prod.fst_neg]
    rw [← hpsi, sub_eq_add_neg, add_assoc]
    rfl

end WalkFamilies
end CoreLean

end
