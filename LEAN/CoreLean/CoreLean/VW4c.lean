module

public import CoreLean.SBW4
public import CoreLean.VW2a
public import CoreLean.VW3d4
public import CoreLean.VW4b

@[expose] public section

/-! # `lem:vertex-walks`(ii): the algebra of the expansion of `𝔰_A`

BALABAN_CORE.tex, proof of `lem:vertex-walks`(ii) (l. 10206–10215). With `λ = λ_A`, `w = [ψ, λ]` and
`k = k₀ + D^*k` (the forms of `eq:vertex-weak` at `(A₂, λ₂) = (A, λ)`), the core writes the scalar part of the vertex as
`ψ_s = i[ψ, λ] + ½RG'θ`, `θ = -iΔ_𝐔w + k` (`eq:vertex-theta`), and expands `G'θ` by the terms of one cube and the
walks of `G'`, and `R = I - P` with `P` inserted between `Σh_□² = 1`. The Lean scalar part
`landauDivergencePsi = (i/2)w + (i/2)Pw + ½RG'k` agrees with it by `RG'Δ_𝐔w = Rw` for `πw = w`
(`Rop_Gp_lap`): `G'Δ'w = w` for the compressed inverse `G'` of `Δ' = Δ_𝐔 + Q'^*𝖺Q'`, and `RG'Q'^*v = 0` for
`π_𝐁v = v` (`Rop_Gp_Qs`), since `PG'Q'^* = G'Q'^*(Q'G'²Q'^*)^{-1}Q'G'²Q'^*`.
* `sum_hhL`, `sum_hhA`, `sum_lin0`, `sum_lin1`, `Rop_Gp_Qs`, `Rop_Gp_lap`, `psi_expansion`. -/

open scoped Matrix.Norms.L2Operator
open Complex

noncomputable section

open Classical

namespace CoreLean
namespace WalkFamilies

open Lattices SeqDom SequenceAverages WalkBridge WalkLocal PartitionUnity SmallFieldDecay CompressedInverse
open SequenceOperators ConcretePairing SFBounds PairConcrete SmallFieldBlocks SequenceSymmetry BlockFormDirichlet
  SequenceIndex

variable {N : ℕ} [NeZero N] {S : SeqDom} {ΩD : Set (Tor (ellT S.L S.mT))} {hM : 12 ≤ S.L ^ S.mM} {hR : 12 * S.L ≤ S.R}

local notation "Fine" => Site (SequenceAverages.N0 S)
local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "DD" => S.ef ⁻¹' ΩD

variable (hD : GridDirichlet S hM hR ΩD) [Fact (S.IsWide ΩD)]

/-! ### The partition of unity on `Ω_D` -/

omit [NeZero N] in
/-- **`Σ_{□ ∈ 𝒟}h_□²l = l`** for `0`-forms which vanish outside `Ω_D`. -/
lemma sum_hhL (l : Fine → Mat) (hl : ∀ x, S.ef x ∉ ΩD → l x = 0) : ∑ q : {q : Cube S hM hR // (toDomainsDirichlet S hM hR hD).InD q}, hhL hD q.1 l = l := by
  funext x
  rw [Finset.sum_apply]
  change ∑ q : {q : Cube S hM hR // (toDomainsDirichlet S hM hR hD).InD q}, ((hWDir S hM hR hD q.1 x : ℝ) : ℂ) • (((hWDir S hM hR hD q.1 x : ℝ) : ℂ) • l x) = l x
  simp only [smul_smul, ← pow_two, ← Complex.ofReal_pow]
  by_cases hx : S.ef x ∈ ΩD
  · rw [← Finset.sum_smul, ← Complex.ofReal_sum, hWDir_sum_D hD hx, Complex.ofReal_one, one_smul]
  · rw [hl x hx]
    simp only [smul_zero, Finset.sum_const_zero]

omit [NeZero N] in
/-- **`Σ_{□ ∈ 𝒟}h_□²A = A`** for `1`-forms which vanish at the sites outside `Ω_D`. -/
lemma sum_hhA (A : Form1 N (SequenceAverages.N0 S)) (hA : ∀ ν x, S.ef x ∉ ΩD → A ν x = 0) : ∑ q : {q : Cube S hM hR // (toDomainsDirichlet S hM hR hD).InD q}, hhA hD q.1 A = A := by
  funext ν x
  rw [Finset.sum_apply, Finset.sum_apply]
  change ∑ q : {q : Cube S hM hR // (toDomainsDirichlet S hM hR hD).InD q}, ((hWDir S hM hR hD q.1 x : ℝ) : ℂ) • (((hWDir S hM hR hD q.1 x : ℝ) : ℂ) • A ν x) = A ν x
  simp only [smul_smul, ← pow_two, ← Complex.ofReal_pow]
  by_cases hx : S.ef x ∈ ΩD
  · rw [← Finset.sum_smul, ← Complex.ofReal_sum, hWDir_sum_D hD hx, Complex.ofReal_one, one_smul]
  · rw [hA ν x hx]
    simp only [smul_zero, Finset.sum_const_zero]

omit [NeZero N] in
/-- The terms of one cube of a linear map on `0`-forms sum to the map. -/
lemma sum_lin0 {E : Type*} [AddCommGroup E] [Module ℂ E] (F : (Fine → Mat) →ₗ[ℂ] E) (l : Fine → Mat)
    (hl : ∀ x, S.ef x ∉ ΩD → l x = 0) :
    ∑ q : {q : Cube S hM hR // (toDomainsDirichlet S hM hR hD).InD q}, F (hhL hD q.1 l) = F l := by
  rw [← map_sum, sum_hhL hD l hl]

omit [NeZero N] in
/-- The terms of one cube of a linear map on `1`-forms sum to the map. -/
lemma sum_lin1 {E : Type*} [AddCommGroup E] [Module ℂ E] (F : Form1 N (SequenceAverages.N0 S) →ₗ[ℂ] E)
    (A : Form1 N (SequenceAverages.N0 S)) (hA : ∀ ν x, S.ef x ∉ ΩD → A ν x = 0) : ∑ q : {q : Cube S hM hR // (toDomainsDirichlet S hM hR hD).InD q}, F (hhA hD q.1 A) = F A := by
  rw [← map_sum, sum_hhA hD A hA]

/-! ### `RG'Δ_𝐔w = Rw` -/

omit [NeZero N] in
/-- **`RG'Q'^*v = 0`** for `π_𝐁v = v`. -/
theorem Rop_Gp_Qs {V W : Type*} [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]
    {PB : Module.End ℂ W} {P0 Gp : Module.End ℂ V} {Q : V →ₗ[ℂ] W} {Qs : W →ₗ[ℂ] V}
    (hG1 : ∀ x, P0 (Gp x) = Gp x) (hPB : ∀ y, PB (PB y) = PB y) (hK : IsUnit (ckern PB (Mop Gp Q Qs)))
    {v : W} (hv : PB v = v) : Rop P0 PB Gp Q Qs (Gp (Qs v)) = 0 := by
  have h : cinv PB (Mop Gp Q Qs) (Mop Gp Q Qs (PB v)) = PB v := cinv_T_P hPB hK v
  rw [hv] at h
  change P0 (Gp (Qs v)) - Gp (Qs (cinv PB (Mop Gp Q Qs) (Mop Gp Q Qs v))) = 0
  rw [h, hG1, sub_self]

/-- **`RG'Δ_𝐔w = Rw`** on the torus for `πw = w`, where the compressed kernels of `Δ'` and `Q'G'²Q'^*` are units and
`π_𝐁Q'w = Q'w`. -/
theorem Rop_Gp_lap {G : GaugeGroup N} (hG : G.LieInput) (U : Config N (SequenceAverages.N0 S))
    (hK0 : IsUnit (ckern (piF0 hG DD) (SequenceOperators.DeltaP S (fun _ => True) (fun W => LogM (W : Mat)) U 1)))
    (hMD : IsUnit (ckern (piB S hG DD) (Mop (SequenceOperators.Gp S hG (fun _ => True) (fun W => LogM (W : Mat)) U 1 DD)
      (Qpseq S (fun _ => True) (fun W => LogM (W : Mat)) U) (QpseqStar S (fun _ => True) (fun W => LogM (W : Mat)) U))))
    {w : Fine → Mat} (hw : piF0 hG DD w = w)
    (hQw : piB S hG DD (Qpseq S (fun _ => True) (fun W => LogM (W : Mat)) U w) =
      Qpseq S (fun _ => True) (fun W => LogM (W : Mat)) U w) :
    RsD S hG (fun _ => True) (fun W => LogM (W : Mat)) U 1 DD
        (SequenceOperators.Gp S hG (fun _ => True) (fun W => LogM (W : Mat)) U 1 DD (Lap (aC S) U w)) =
      RsD S hG (fun _ => True) (fun W => LogM (W : Mat)) U 1 DD w := by
  set Gpo := SequenceOperators.Gp S hG (fun _ => True) (fun W => LogM (W : Mat)) U 1 DD
  set Qp := Qpseq S (fun _ => True) (fun W => LogM (W : Mat)) U
  set Qs := QpseqStar S (fun _ => True) (fun W => LogM (W : Mat)) U
  set c : BPt S → ℂ := fun y : BPt S => ((aseq 1 S.L y.1.1 : ℝ) : ℂ) * (((y.ay : ℝ) : ℂ) ^ 2)⁻¹
  have hDP : Lap (aC S) U w = SequenceOperators.DeltaP S (fun _ => True) (fun W => LogM (W : Mat)) U 1 w - Qs (mulW c (Qp w)) := by
    change _ = (Ds1L ((a0 S : ℝ) : ℂ) U (D0L ((a0 S : ℝ) : ℂ) U w) + Qs (mulW c (Qp w))) - Qs (mulW c (Qp w))
    rw [add_sub_cancel_right]
    rfl
  have hGD : Gpo (SequenceOperators.DeltaP S (fun _ => True) (fun W => LogM (W : Mat)) U 1 w) = w := by
    have h := cinv_T_P (fun f => piF0_idem hG DD f) hK0 w
    rw [hw] at h
    exact h
  have hv : piB S hG DD (mulW c (Qp w)) = mulW c (Qp w) := by
    funext y
    change (if ptOfBP S y ∈ BD S DD then piProj hG (c y • Qp w y) else 0) = c y • Qp w y
    have hy := congrFun hQw y
    change (if ptOfBP S y ∈ BD S DD then piProj hG (Qp w y) else 0) = Qp w y at hy
    split_ifs at hy ⊢ with hb
    · rw [proj_smul, hy]
    · rw [← hy, smul_zero]
  have hR0 := Rop_Gp_Qs (P0 := piF0 hG DD) (Gp := Gpo) (Q := Qp) (Qs := Qs)
    (fun x => P_cinv (fun f => piF0_idem hG DD f) x) (fun y => piB_idem S hG DD y) hMD hv
  rw [hDP, map_sub, hGD, map_sub]
  change _ - Rop (piF0 hG DD) (piB S hG DD) Gpo Qp Qs (Gpo (Qs (mulW c (Qp w)))) = _
  rw [hR0, sub_zero]

/-! ### The scalar part of the vertex -/

omit [NeZero N] in
/-- `π[ψ, λ] = [ψ, λ]` for `πλ = λ` and `ψ` `𝔤^c`-valued. -/
lemma brk_fixed {G : GaugeGroup N} (hG : G.LieInput) [NeZero N] (D : Set Fine) (ψ lam : Fine → Mat)
    (hlam : piF0 hG D lam = lam) (hψ : ∀ x, ψ x ∈ G.lieC) :
    piF0 hG D (fun x => brk (ψ x) (lam x)) = fun x => brk (ψ x) (lam x) := by
  funext x
  have hl := congrFun hlam x
  change D.indicator (fun z => piProj hG (lam z)) x = lam x at hl
  change D.indicator (fun z => piProj hG (brk (ψ z) (lam z))) x = _
  by_cases hx : x ∈ D
  · rw [Set.indicator_of_mem hx] at hl ⊢
    exact RelativeAverage.piProj_self hG
      (GaugeGroup.commutator_mem_lieC hG (hψ x) (hl ▸ proj_mem hG (lam x)))
  · rw [Set.indicator_of_notMem hx] at hl ⊢
    rw [← hl]
    simp [brk]

/-- **The scalar part of the vertex as the sum of its terms**: with `w = [ψ, λ_A]`, `k = k₀ + D^*k` at `(A, λ_A)`
and `Y = G_aπ(½k + Δ_𝐔(-(i/2)w))`, `i w + Y - PY = ψ_s`. -/
theorem psi_expansion {G : GaugeGroup N} (hG : G.LieInput) (Φ : Quad S N) (hUc : ∀ μ x, Φ.U μ x ∈ G.complexified)
    (hWS : ∀ y ∈ detB S.toDomSeq, ∀ x ∈ Blk S.toDomSeq ((S.toDomSeq).sc y) y, Wf S Φ.U y x ∈ G.complexified)
    (hΔ : IsUnit (CompressedInverse.ckern (piD (S.ef ⁻¹' ΩD)) (DeltaS S.toDomSeq Φ.U (Wf S Φ.U)))) (hMD : UnitMD S hG (quadData DD Φ)) (hψ : ∀ x, Φ.ψ x ∈ G.lieC)
    (A : Form1 N (SequenceAverages.N0 S)) :
    let lam := lamD hG DD Φ A
    let w : Fine → Mat := fun x => brk (Φ.ψ x) (lam x)
    let kk := k0V (aC S) Φ.U A lam Φ.K Φ.ψ Φ.p + Ds1L (aC S) Φ.U (kV (aC S) Φ.U A lam Φ.K Φ.ψ Φ.p)
    let Y := Gaop ΩD Φ.U (piF0 hG Set.univ ((1 / 2 : ℂ) • kk + Lap (aC S) Φ.U ((-(I / 2)) • w)))
    I • w + Y - PsD S hG (fun _ => True) (fun W => LogM (W : Mat)) Φ.U 1 DD Y =
      landauDivergencePsi hG (quadData DD Φ) Φ.K Φ.ψ Φ.p A := by
  intro lam w kk Y
  set Gpo := SequenceOperators.Gp S hG (fun _ => True) (fun W => LogM (W : Mat)) Φ.U 1 DD
  set R := RsD S hG (fun _ => True) (fun W => LogM (W : Mat)) Φ.U 1 DD
  set P := PsD S hG (fun _ => True) (fun W => LogM (W : Mat)) Φ.U 1 DD
  obtain ⟨hG1, hG2⟩ := Gp_S_eq hG Φ.U hUc hWS hΔ
  have hY : Y = Gpo ((1 / 2 : ℂ) • kk + Lap (aC S) Φ.U ((-(I / 2)) • w)) := by
    change ((Gaop ΩD Φ.U * piF0 hG Set.univ : Module.End ℂ (Fine → Mat)) _) = _
    rw [← hG2, ← hG1]
  have hlam : piF0 hG DD lam = lam := dirichletGaugeFunction_supported hG (quadData DD Φ) A
  have hw : piF0 hG DD w = w := brk_fixed hG DD Φ.ψ lam hlam hψ
  have hQw := scalar_average_retained S hG Φ.U DD (fun x hx => ((Fact.out : WideDom S DD).hwide x hx).1) hWS w hw
  have hRL := Rop_Gp_lap hG Φ.U (unitG'_dir hG Φ hUc hWS hΔ) hMD hw hQw
  have hRY : Y - P Y = R Y := by
    change Y - P Y = piF0 hG DD Y - P Y
    have hsupp : ∀ v, piF0 hG DD (Gpo v) = Gpo v := fun v => P_cinv (fun f => piF0_idem hG DD f) v
    rw [hY, hsupp]
  have hRw : R w = w - P w := by
    change piF0 hG DD w - P w = _
    rw [hw]
  rw [add_sub_assoc, hRY, hY, map_add, map_smul, map_add, map_smul, Lap_smul_a, map_smul, map_smul, hRL, hRw]
  show _ = (I / 2) • w + (I / 2) • P w + (1 / 2 : ℂ) • R (Gpo kk)
  module

end WalkFamilies
end CoreLean

end
