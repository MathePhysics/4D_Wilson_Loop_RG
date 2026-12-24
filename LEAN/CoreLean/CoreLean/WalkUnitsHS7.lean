/-
`lem:walk-units`(ii) for `ζE'u` on the given sequence (BALABAN_CORE.tex): `E'u = h_□G'_□K'(h_□)u`, the operator `K'(h_□)`
of the given sequence at `𝐔`, `G'_□` of the local sequence of the cube.

* `units_ii_Ep_S`: `‖ζE'μ‖^{(j(y))}_β` with the transports of `𝐔`, by `units_ii_assembleP` with the locality on the sites
  of the blocks of `ptsQ`; the gauge transformation of `E'` at every site from `commE_transfer` and `cinv_P` (`G'_□`
  reads its argument on the Dirichlet domain only), the frame bounds from `holder_Ep` and `sup_Ep` with `conv_Ep`.
-/
module

public import CoreLean.WalkUnitsHS6

@[expose] public section

open Set
open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean
namespace WalkLocal

open Lattices SeqDom Blocks SmallFieldBlocks SFBox SFBox.SeqDomBox SFLocal LocalLaplacian InteriorSchauder
  SmallFieldDecay SmallFieldCoercivity SequenceOperators CompressedInverse SFBounds WalkBridge PartitionUnity

variable {N : ℕ}

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "GLN" => (Matrix (Fin N) (Fin N) ℂ)ˣ

variable {S : SeqDom} (hM : 12 ≤ S.L ^ S.mM) (hR : 12 * S.L ≤ S.R) {q : (WalkBridge.toScales S hM hR).Idx}
  (hq : (WalkBridge.toDomains S hM hR).InD q) {e m' : ℕ} (hme : m' + 1 ≤ e) (heM : e + 1 ≤ S.mM)

/-- `K'(h)` is linear in its argument. -/
lemma commE_sub {n : ℕ} [NeZero n] (Sd : Blocks.DomSeq n) (U : Config N n) (W : Site n → Site n → GLN)
    (h : Site n → ℝ) (x : Site n) (l l' : Site n → Mat) :
    commE Sd U W h x (l - l') = commE Sd U W h x l - commE Sd U W h x l' := by
  have hm : hmul h (l - l') = hmul h l - hmul h l' := by
    funext w; simp only [hmul, Pi.sub_apply, smul_sub]
  simp only [commE, map_sub, hm, Pi.sub_apply, smul_sub]
  abel
/-- **`lem:walk-units`(ii), `ζE'λ` on the given sequence**, with the transports of `𝐔`, at the scale `j(y)`. -/
theorem units_ii_Ep_S [NeZero N] (hM3 : 3 ≤ S.mM) (U : Config N (SequenceAverages.N0 S))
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
          (Wf (cubeT hM hR hq hme heM)
            ((cfgX (truncD (cubeT hM hR hq hme heM) (cubeD (S := S) hM hR hq hme heM) B)).gauge u)))
    (hDg : DeltaS (cubeT hM hR hq hme heM).toDomSeq
          ((cfgX (truncD (cubeT hM hR hq hme heM) (cubeD (S := S) hM hR hq hme heM) B)).gauge u)
          (Wf (cubeT hM hR hq hme heM)
            ((cfgX (truncD (cubeT hM hR hq hme heM) (cubeD (S := S) hM hR hq hme heM) B)).gauge u)) *
        SFCov.AdL0 (cubeT hM hR hq hme heM) u =
      SFCov.AdL0 (cubeT hM hR hq hme heM) u *
        DeltaS (cubeT hM hR hq hme heM).toDomSeq
          (cfgX (truncD (cubeT hM hR hq hme heM) (cubeD (S := S) hM hR hq hme heM) B))
          (Wf (cubeT hM hR hq hme heM) (cfgX (truncD (cubeT hM hR hq hme heM) (cubeD (S := S) hM hR hq hme heM) B))))
    (hbond : ∀ μ z, z ∈ nearD (cubeT hM hR hq hme heM) (cubeD (S := S) hM hR hq hme heM) →
      U μ z = (cfgX (truncD (cubeT hM hR hq hme heM) (cubeD (S := S) hM hR hq hme heM) B)).gauge u μ z)
    {C1 C2 : ℝ} (hC10 : 0 ≤ C1) (hC1 : ∀ x y, |prof x - prof y| ≤ C1 * |x - y|) (hC20 : 0 ≤ C2)
    (hC2 : ∀ x a b, |prof (x + a + b) - prof (x + a) - prof (x + b) + prof x| ≤ C2 * (|a| * |b|))
    {y : Site (SequenceAverages.N0 S)} (hy : y ∈ ptsQ hM hR (q := q))
    {β : ℝ} (hβ0 : 0 < β) (hβ1 : β < 1) (ζ : Site (SequenceAverages.N0 S) → ℝ) {Zβ Zi : ℝ} (hZβ : 0 ≤ Zβ) (hZi : 0 ≤ Zi)
    (hζs : ∀ x, (S.L : ℝ) ^ (S.toDomSeq).sc y ≤ (dinf x y : ℝ) → ζ x = 0) (hζb : ∀ x, |ζ x| ≤ Zi)
    (hζm : ∀ x x', (Blocks.d1 x x' : ℝ) ≤ (S.L : ℝ) ^ (S.toDomSeq).sc y →
      |ζ x - ζ x'| ≤ Zβ * ((Blocks.d1 x x' : ℝ) / (S.L : ℝ) ^ (S.toDomSeq).sc y) ^ β)
    (μ : Site (SequenceAverages.N0 S) → Mat) (ν : Site (SequenceAverages.N0 S) → ℝ) (hν0 : ∀ z, 0 ≤ ν z)
    (hν : ∀ z ∈ ptsQ hM hR (q := q), ∀ x', bc S.toDomSeq x' = z → hs (μ x') ≤ ν z) :
    Transports.holderNorm S.L ((S.toDomSeq).sc y) U β
        (fun (_ : Unit) x => ((ζ x : ℝ) : ℂ) • hmul (hW S hM hR q) (Gp' (cubeT hM hR hq hme heM).toDomSeq U
          (Wf (cubeT hM hR hq hme heM) U) (cubeD (S := S) hM hR hq hme heM)
          (fun x => commE S.toDomSeq U (Wf S U) (hW S hM hR q) x μ)) x) ≤
      ∑ z ∈ ptsQ hM hR (q := q), (QV (cubeT hM hR hq hme heM) N δ β
          (Zβ + Zi * mh1 hM hR (q := q) C1 * (S.L : ℝ) ^ (S.toDomSeq).sc y) Zi ((S.toDomSeq).sc y) *
          (Real.exp (δ * (S.L + 2)) * (S.L : ℝ) ^ 3) *
          (16 * S.L * Csc (cubeT hM hR hq hme heM) N *
            ((4 * N + 9) * mh1 hM hR (q := q) C1 * (S.L : ℝ) ^ 4 * (S.L : ℝ) ^ (2 * (S.toDomSeq).sc y) +
              8 * mh2 hM hR (q := q) C1 C2 * (S.L : ℝ) ^ 6 * (S.L : ℝ) ^ (3 * (S.toDomSeq).sc y)))) *
        (Real.exp (-(δ * S.dF y z)) * ν z) +
      12 * S.L * α₁ * (Zi * (Real.sqrt N * ∑ z ∈ ptsQ hM hR (q := q),
        (QS (cubeT hM hR hq hme heM) N δ ((S.toDomSeq).sc y) * (Real.exp (δ * (S.L + 2)) * (S.L : ℝ) ^ 3) *
          (16 * S.L * Csc (cubeT hM hR hq hme heM) N *
            ((4 * N + 9) * mh1 hM hR (q := q) C1 * (S.L : ℝ) ^ 4 * (S.L : ℝ) ^ (2 * (S.toDomSeq).sc y) +
              8 * mh2 hM hR (q := q) C1 C2 * (S.L : ℝ) ^ 6 * (S.L : ℝ) ^ (3 * (S.toDomSeq).sc y)))) *
        (Real.exp (-(δ * S.dF y z)) * ν z))) := by
  classical
  set T := cubeT hM hR hq hme heM
  set ΩD := cubeD (S := S) hM hR hq hme heM
  set X := truncD T ΩD B
  set V := cfgX X
  set h := hW S hM hR q
  set m1 := mh1 hM hR (q := q) C1
  set m2 := mh2 hM hR (q := q) C1 C2
  have hδ := H.hδ0
  have hα0 := H.hα0
  have hL1 : (1 : ℝ) ≤ S.L := by exact_mod_cast (show 1 ≤ S.L by have := S.three_le_L; omega)
  have hh1 : ∀ z, |h z| ≤ 1 := hW_abs_le hM hR hq
  have hm1 : ∀ μ' z, |h (z + unit _ μ') - h z| ≤ m1 ∧ |h (z - unit _ μ') - h z| ≤ m1 := fun μ' z =>
    hW_first hM hR hC10 hC1 q z μ'
  have hm2 : ∀ μ' z, |h (z + unit _ μ') + h (z - unit _ μ') - 2 * h z| ≤ m2 := fun μ' z =>
    hW_second hM hR hC10 hC1 hC20 hC2 q z μ'
  have hm10 : 0 ≤ m1 := (abs_nonneg _).trans (hm1 0 y).1
  have hm20 : 0 ≤ m2 := (abs_nonneg _).trans (hm2 0 y)
  have hhl : ∀ x x', |h x - h x'| ≤ m1 * Blocks.d1 x x' :=
    LipSteps.lip_of_steps h (fun z μ' => (hm1 μ' z).1)
  obtain ⟨hyT, hscy⟩ := ptsQ_T hM hR hq hme heM hM3 hy
  have hsy := ptsQ_scale hM hR hq hM3 hy
  have hsupp : ∀ x, ζ x ≠ 0 → (dinf x y : ℝ) < (S.L : ℝ) ^ (S.toDomSeq).sc y := fun x hx => by
    by_contra hc; push_neg at hc; exact hx (hζs x hc)
  -- the operators
  set AU : Module.End ℂ (Site (SequenceAverages.N0 S) → Mat) := hmulL h ∘ₗ Gp' T.toDomSeq U (Wf T U) ΩD ∘ₗ
    (hmulL h ∘ₗ DeltaS S.toDomSeq U (Wf S U) - DeltaS S.toDomSeq U (Wf S U) ∘ₗ hmulL h) with hAUdef
  set AV : Module.End ℂ (Site (SequenceAverages.N0 S) → Mat) := hmulL h ∘ₗ Gp' T.toDomSeq V (Wf T V) ΩD ∘ₗ
    (hmulL (n := SequenceAverages.N0 T) h ∘ₗ DeltaS T.toDomSeq V (Wf T V) -
      DeltaS T.toDomSeq V (Wf T V) ∘ₗ hmulL (n := SequenceAverages.N0 T) h) with hAVdef
  have hAUe : ∀ μ' x, AU μ' x =
      hmul h (Gp' T.toDomSeq U (Wf T U) ΩD (fun x => commE S.toDomSeq U (Wf S U) h x μ')) x := fun μ' x => rfl
  have hAVe : ∀ l x, AV l x =
      hmul h (Gp' T.toDomSeq V (Wf T V) ΩD (fun x => commE T.toDomSeq V (Wf T V) h x l)) x := fun l x => rfl
  -- the gauge transformation at every site
  have hAUx : ∀ μ' x, AU μ' x = Ad (u x) (AV (SFCov.AdL0 T (fun z => (u z)⁻¹) μ') x) := by
    intro μ' x
    have hG : Gp' T.toDomSeq U (Wf T U) ΩD (fun x => commE S.toDomSeq U (Wf S U) h x μ') =
        SFCov.AdL0 T u (Gp' T.toDomSeq V (Wf T V) ΩD
          (SFCov.AdL0 T (fun z => (u z)⁻¹) (fun x => commE S.toDomSeq U (Wf S U) h x μ'))) := by
      rw [hGp]; rfl
    have hPD : piD ΩD (SFCov.AdL0 T (fun z => (u z)⁻¹) (fun x => commE S.toDomSeq U (Wf S U) h x μ')) =
        piD ΩD (fun x => commE T.toDomSeq V (Wf T V) h x (SFCov.AdL0 T (fun z => (u z)⁻¹) μ')) := by
      funext z
      have e1 := piD_apply ΩD (SFCov.AdL0 T (fun z => (u z)⁻¹) (fun x => commE S.toDomSeq U (Wf S U) h x μ')) z
      have e2 := piD_apply ΩD (fun x => commE T.toDomSeq V (Wf T V) h x (SFCov.AdL0 T (fun z => (u z)⁻¹) μ')) z
      by_cases hz : z ∈ ΩD
      · rw [if_pos hz] at e1 e2
        exact e1.trans ((commE_transfer hM hR hq hme heM hM3 U B u hDl hDg hz μ').trans e2.symm)
      · rw [if_neg hz] at e1 e2
        exact e1.trans e2.symm
    have hP2 : Gp' T.toDomSeq V (Wf T V) ΩD
          (SFCov.AdL0 T (fun z => (u z)⁻¹) (fun x => commE S.toDomSeq U (Wf S U) h x μ')) =
        Gp' T.toDomSeq V (Wf T V) ΩD (fun x => commE T.toDomSeq V (Wf T V) h x (SFCov.AdL0 T (fun z => (u z)⁻¹) μ')) := by
      exact (CompressedInverse.cinv_P (P := piD ΩD) (T := DeltaS T.toDomSeq V (Wf T V)) (piD_idem ΩD) _).symm.trans
        ((congrArg (cinv (piD ΩD) (DeltaS T.toDomSeq V (Wf T V))) hPD).trans
          (CompressedInverse.cinv_P (P := piD ΩD) (T := DeltaS T.toDomSeq V (Wf T V)) (piD_idem ΩD) _))
    have key : hmul h (Gp' T.toDomSeq U (Wf T U) ΩD (fun x => commE S.toDomSeq U (Wf S U) h x μ')) x =
        Ad (u x) (hmul h (Gp' T.toDomSeq V (Wf T V) ΩD
          (fun x => commE T.toDomSeq V (Wf T V) h x (SFCov.AdL0 T (fun z => (u z)⁻¹) μ'))) x) := by
      rw [hG, hP2]
      show ((h x : ℝ) : ℂ) • Ad (u x) _ = Ad (u x) (((h x : ℝ) : ℂ) • _)
      rw [Ad_smul]
    exact (hAUe μ' x).trans (key.trans (congrArg (Ad (u x)) (hAVe _ x).symm))
  -- the locality on the sites of the blocks of `ptsQ`
  have hloc : ∀ x, ∀ l l' : Site (SequenceAverages.N0 S) → Mat,
      (∀ z, bc S.toDomSeq z ∈ ptsQ hM hR (q := q) → l z = l' z) → AV l x = AV l' x := by
    intro x l l' hll
    have hc : (fun x => commE T.toDomSeq V (Wf T V) h x l) = (fun x => commE T.toDomSeq V (Wf T V) h x l') := by
      funext z
      have h0 := commE_T_zero_off hM hR hq hme heM hM3 V (Wf T V) (l - l')
        (fun w hw => by rw [Pi.sub_apply, hll w hw, sub_self]) z
      have hs := commE_sub T.toDomSeq V (Wf T V) h z l l'
      exact sub_eq_zero.1 (hs.symm.trans h0)
    exact (hAVe l x).trans ((congrArg (fun w => hmul h (Gp' T.toDomSeq V (Wf T V) ΩD w) x) hc).trans
      (hAVe l' x).symm)
  -- the constants
  have hZ1 : 0 ≤ Zβ + Zi * m1 * (S.L : ℝ) ^ (S.toDomSeq).sc y := by positivity
  have hQV := QV_nonneg T N (δ := δ) hβ0 hβ1 hZ1 hZi ((S.toDomSeq).sc y)
  have hQS := QS_nonneg T N δ ((S.toDomSeq).sc y)
  have hCs : 0 ≤ Csc T N := by unfold Csc; positivity
  have hN : (0 : ℝ) ≤ N := Nat.cast_nonneg N
  have hKH : 0 ≤ QV T N δ β (Zβ + Zi * m1 * (S.L : ℝ) ^ (S.toDomSeq).sc y) Zi ((S.toDomSeq).sc y) *
      (Real.exp (δ * (S.L + 2)) * (S.L : ℝ) ^ 3) * (16 * S.L * Csc T N *
        ((4 * N + 9) * m1 * (S.L : ℝ) ^ 4 * (S.L : ℝ) ^ (2 * (S.toDomSeq).sc y) +
          8 * m2 * (S.L : ℝ) ^ 6 * (S.L : ℝ) ^ (3 * (S.toDomSeq).sc y))) := by positivity
  have hKS : 0 ≤ QS T N δ ((S.toDomSeq).sc y) * (Real.exp (δ * (S.L + 2)) * (S.L : ℝ) ^ 3) * (16 * S.L * Csc T N *
        ((4 * N + 9) * m1 * (S.L : ℝ) ^ 4 * (S.L : ℝ) ^ (2 * (S.toDomSeq).sc y) +
          8 * m2 * (S.L : ℝ) ^ 6 * (S.L : ℝ) ^ (3 * (S.toDomSeq).sc y))) := by positivity
  -- the data of a block of `ptsQ`
  have hblock : ∀ z ∈ ptsQ hM hR (q := q), z ∈ detB T.toDomSeq ∧ T.toDomSeq.sc z = S.toDomSeq.sc z ∧
      (S.toDomSeq).sc z ≤ (S.toDomSeq).sc y + 2 ∧
      ∀ x ∈ Blk T.toDomSeq (T.toDomSeq.sc z) z, ∀ x' ∈ Blk T.toDomSeq (T.toDomSeq.sc z) z,
        |h x - h x'| ≤ m1 * (S.L : ℝ) ^ (S.toDomSeq).sc z := by
    intro z hz
    obtain ⟨hzT, hscz⟩ := ptsQ_T hM hR hq hme heM hM3 hz
    have hsz := ptsQ_scale hM hR hq hM3 hz
    have hzS : z ∈ detB S.toDomSeq := (Finset.mem_filter.1 hz).1
    refine ⟨hzT, hscz, by omega, fun x hx x' hx' => ?_⟩
    rw [hscz] at hx hx'
    exact hW_osc hM hR hq hC10 hC1 hzS hx hx'
  have hζsT : ∀ x, (T.L : ℝ) ^ (T.toDomSeq).sc y ≤ (dinf x y : ℝ) → ζ x = 0 := by rw [hscy]; exact hζs
  have hζmT : ∀ x x', (Blocks.d1 x x' : ℝ) ≤ (T.L : ℝ) ^ (T.toDomSeq).sc y →
      |ζ x - ζ x'| ≤ Zβ * ((Blocks.d1 x x' : ℝ) / (T.L : ℝ) ^ (T.toDomSeq).sc y) ^ β := by rw [hscy]; exact hζm
  -- the frame bound of the Hölder norm
  have hframeH : ∀ z ∈ ptsQ hM hR (q := q), ∀ (l : Site (SequenceAverages.N0 S) → Mat),
      (∀ x', x' ∉ Blk S.toDomSeq ((S.toDomSeq).sc z) z → l x' = 0) → ∀ Λ : ℝ, 0 ≤ Λ → (∀ x', hs (l x') ≤ Λ) →
      Transports.holderNorm S.L ((S.toDomSeq).sc y) (SmallPlaquettes.triv : Config N (SequenceAverages.N0 S)) β
        (fun (_ : Unit) x => ((ζ x : ℝ) : ℂ) • AV l x) ≤
        (QV T N δ β (Zβ + Zi * m1 * (S.L : ℝ) ^ (S.toDomSeq).sc y) Zi ((S.toDomSeq).sc y) *
          (Real.exp (δ * (S.L + 2)) * (S.L : ℝ) ^ 3) * (16 * S.L * Csc T N *
            ((4 * N + 9) * m1 * (S.L : ℝ) ^ 4 * (S.L : ℝ) ^ (2 * (S.toDomSeq).sc y) +
              8 * m2 * (S.L : ℝ) ^ 6 * (S.L : ℝ) ^ (3 * (S.toDomSeq).sc y)))) *
          (Real.exp (-(δ * T.dF y z)) * Λ) := by
    intro z hz l hl Λ hΛ hlb
    obtain ⟨hzT, hscz, hjz, hh3⟩ := hblock z hz
    have hlT : ∀ x', x' ∉ Blk T.toDomSeq (T.toDomSeq.sc z) z → l x' = 0 := fun x' hx' => by
      rw [hscz] at hx'; exact hl x' hx'
    have hb := holder_Ep H h hh1 hm1 hhl hm2 (by positivity : 0 ≤ m1 * (S.L : ℝ) ^ (S.toDomSeq).sc z) hzT hh3 hΛ
      hlT hlb hβ0 hβ1 ζ hZβ hZi hζsT hζb hζmT
    rw [hscy] at hb
    refine hb.trans ?_
    have hphi : phiY T δ z y = δ * T.dF y z := rfl
    rw [hphi]
    unfold M0
    rw [hscz]
    exact conv_Ep T N hQV hm10 hm20 hΛ (Real.exp_pos _).le hjz
  -- the frame bound of the values near `y`
  have hframeS : ∀ x, (dinf x y : ℝ) < 2 * (S.L : ℝ) ^ (S.toDomSeq).sc y → ∀ z ∈ ptsQ hM hR (q := q),
      ∀ (l : Site (SequenceAverages.N0 S) → Mat),
      (∀ x', x' ∉ Blk S.toDomSeq ((S.toDomSeq).sc z) z → l x' = 0) → ∀ Λ : ℝ, 0 ≤ Λ → (∀ x', hs (l x') ≤ Λ) →
      hs (AV l x) ≤
        (QS T N δ ((S.toDomSeq).sc y) * (Real.exp (δ * (S.L + 2)) * (S.L : ℝ) ^ 3) * (16 * S.L * Csc T N *
            ((4 * N + 9) * m1 * (S.L : ℝ) ^ 4 * (S.L : ℝ) ^ (2 * (S.toDomSeq).sc y) +
              8 * m2 * (S.L : ℝ) ^ 6 * (S.L : ℝ) ^ (3 * (S.toDomSeq).sc y)))) *
          (Real.exp (-(δ * T.dF y z)) * Λ) := by
    intro x hx z hz l hl Λ hΛ hlb
    obtain ⟨hzT, hscz, hjz, hh3⟩ := hblock z hz
    have hlT : ∀ x', x' ∉ Blk T.toDomSeq (T.toDomSeq.sc z) z → l x' = 0 := fun x' hx' => by
      rw [hscz] at hx'; exact hl x' hx'
    have hxT : (dinf x y : ℝ) < 2 * (T.L : ℝ) ^ (T.toDomSeq).sc y := by rw [hscy]; exact hx
    have hb := sup_Ep H h hh1 hm1 hm2 (by positivity : 0 ≤ m1 * (S.L : ℝ) ^ (S.toDomSeq).sc z) hzT hxT hh3 hΛ hlT hlb
    rw [hscy] at hb
    refine hb.trans ?_
    have hphi : phiY T δ z y = δ * T.dF y z := rfl
    rw [hphi]
    unfold M0
    rw [hscz]
    exact conv_Ep T N hQS hm10 hm20 hΛ (Real.exp_pos _).le hjz
  -- the bound of the values
  have hF : ∀ x, ‖((ζ x : ℝ) : ℂ) • AU μ x‖ ≤ Zi * (Real.sqrt N * ∑ z ∈ ptsQ hM hR (q := q),
      (QS T N δ ((S.toDomSeq).sc y) * (Real.exp (δ * (S.L + 2)) * (S.L : ℝ) ^ 3) * (16 * S.L * Csc T N *
          ((4 * N + 9) * m1 * (S.L : ℝ) ^ 4 * (S.L : ℝ) ^ (2 * (S.toDomSeq).sc y) +
            8 * m2 * (S.L : ℝ) ^ 6 * (S.L : ℝ) ^ (3 * (S.toDomSeq).sc y)))) *
        (Real.exp (-(δ * S.dF y z)) * ν z)) := by
    intro x
    have hsum0 : 0 ≤ ∑ z ∈ ptsQ hM hR (q := q),
        (QS T N δ ((S.toDomSeq).sc y) * (Real.exp (δ * (S.L + 2)) * (S.L : ℝ) ^ 3) * (16 * S.L * Csc T N *
          ((4 * N + 9) * m1 * (S.L : ℝ) ^ 4 * (S.L : ℝ) ^ (2 * (S.toDomSeq).sc y) +
            8 * m2 * (S.L : ℝ) ^ 6 * (S.L : ℝ) ^ (3 * (S.toDomSeq).sc y)))) *
        (Real.exp (-(δ * S.dF y z)) * ν z) :=
      Finset.sum_nonneg fun z _ => mul_nonneg hKS (mul_nonneg (Real.exp_pos _).le (hν0 z))
    by_cases hζx : ζ x = 0
    · rw [hζx]; simp only [Complex.ofReal_zero, zero_smul, norm_zero]; positivity
    have hdx : (dinf x y : ℝ) < 2 * (S.L : ℝ) ^ (S.toDomSeq).sc y := by
      have := hsupp x hζx
      have : (0 : ℝ) ≤ (S.L : ℝ) ^ (S.toDomSeq).sc y := by positivity
      linarith
    have hv := S_level_VP hM hR hq hme heM u hu AU AV hKS hδ.le (y := y) (x0 := x)
      (fun z => bc S.toDomSeq z ∈ ptsQ hM hR (q := q)) (fun z hz => hz) (fun μ' => hAUx μ' x) (hloc x)
      (hframeS x hdx) μ ν hν0 hν
    rw [norm_smul, Complex.norm_real, Real.norm_eq_abs]
    calc |ζ x| * ‖AU μ x‖ ≤ Zi * (Real.sqrt N * hs (AU μ x)) :=
          mul_le_mul (hζb x) (opNorm_le_sqrt_mul_hs _) (norm_nonneg _) hZi
      _ ≤ _ := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hv (Real.sqrt_nonneg _)) hZi
  exact units_ii_assembleP hM hR hq hme heM hM3 U B u hu H hbond hy hβ0.le hβ1.le ζ hζs AU AV hKH
    (fun z => bc S.toDomSeq z ∈ ptsQ hM hR (q := q)) (fun z hz => hz) (fun μ' x _ => hAUx μ' x) hloc hframeH
    μ ν hν0 hν hF

end WalkLocal
end CoreLean

end
