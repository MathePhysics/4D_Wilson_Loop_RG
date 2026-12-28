module

public import CoreLean.BlockInverseWalksFinal
public import CoreLean.UnitWalksStatement
public import CoreLean.RetainedLandauOperatorsComplexAverage

@[expose] public section

/-! # `lem:unit-form-walks`, (UF2): the first term of the form at the second entry zero

On a wide Dirichlet domain `Ω_D` (core l. 7911, l. 9775) and at `𝐉 = 0`, the operator `(QG₁Q^*)^{-1}` of the form of the
unit lattice (`firstOp`, built from the compressed layer solve `retainedLayerInverseL` on the set `S` of the layer
bonds with both ends in `Ω_D`) is the inverse on `S` of the shifted operator `Y + Σ𝒵` of `lem:block-inverse-walks`
composed with the projection `π` to `𝔤^c`, provided `Q` maps the compressed forms to `𝔤^c`-valued data (`hQ`, at the
pairs of `thm:walks` by `hQ_of_walkConfig`).

* `layerInverse_eq_shifted_cinv`: `retainedLayerInverseL ν = Invπν` for the compressed inverse `F = cinv π X` of any
  operator `X`, `Inv` the inverse of `QFQ^* + Σ𝒵` on `S`. For `𝔤^c`-valued data `x` on `S` it holds
  `Inv(1_SYx) = x`, since `Σ𝒵x = 0` on `S`. Hence the scaled layer kernel is invertible: an element `u` of its
  kernel gives such an `x` with `1_SYx = 0` (`retainedLayerGreenKernel_solve`), so that `x = 0` and `u = 0`. The solve
  `x` of `ν` is `𝔤^c`-valued with `πYx = πν` on `S` (`retainedLayerGreenSolve_projected`), and `Yx` is `𝔤^c`-valued by
  `hQ`, so `x = Inv(1_Sπν) = Invπν`.
* `layerInverse_eq_shifted`: the case `F = G`. -/

open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean
namespace WalkFamilies

open Lattices SeqDom SequenceAverages SequenceIndex WalkLocal SFBounds BlockFormDirichlet WalkBridge PartitionUnity
  SequenceOperators CompressedInverse RetainedUnit

variable {N : ℕ} [NeZero N] {S : SeqDom} {hM : 12 ≤ S.L ^ S.mM} {hR : 12 * S.L ≤ S.R}
  {G : GaugeGroup N} (hG : G.LieInput)

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "logM" => fun W : Matˣ => LogM (W : Mat)

omit [NeZero N] in
/-- On the torus every bond of the layers is retained. -/
lemma mem_retained_univ (c : LBond S) : c ∈ retainedLayerBonds S (Set.univ : Set (Tor (ellT S.L S.mT))) :=
  ⟨Set.mem_univ _, Set.mem_univ _⟩

omit [NeZero N] in
/-- On the torus the zero extension of retained data is the data. -/
lemma extendLayerData_univ (ν : retainedLayerBonds S (Set.univ : Set (Tor (ellT S.L S.mT))) → Mat) (c : LBond S) :
    extendLayerData S ν c = ν ⟨c, mem_retained_univ c⟩ := by
  classical
  unfold extendLayerData
  rw [dite_cond_eq_true (eq_true (mem_retained_univ c))]

omit [NeZero N] in
/-- The zero extension of retained data at a retained bond is the data. -/
lemma extendLayerData_of_mem {ΩD : Set (Tor (ellT S.L S.mT))} (ν : retainedLayerBonds S ΩD → Mat) {c : LBond S}
    (hc : c ∈ retainedLayerBonds S ΩD) : extendLayerData S ν c = ν ⟨c, hc⟩ := by
  classical
  unfold extendLayerData
  rw [dite_cond_eq_true (eq_true hc)]

/-- The zero extension of `𝔤^c`-valued data is `𝔤^c`-valued. -/
lemma extendLayerData_mem_lieC {ΩD : Set (Tor (ellT S.L S.mT))} (ν : retainedLayerBonds S ΩD → Mat)
    (hν : ∀ c, ν c ∈ G.lieC) (c : LBond S) : extendLayerData S ν c ∈ G.lieC := by
  by_cases hc : c ∈ retainedLayerBonds S ΩD
  · rw [extendLayerData_of_mem ν hc]
    exact hν _
  · rw [extendLayerData_zero S ν hc]
    exact GaugeGroup.lie_subset_lieC G.zero_mem_lie

variable {ΩD : Set (Tor (ellT S.L S.mT))}

/-- `Σ𝒵` vanishes on `𝔤^c`-valued data at the bonds whose first end lies in `Ω_D`. -/
lemma zsum_of_lieC (m : ℝ) (hD : GridDirichlet S hM hR ΩD) {x : LBond S → Mat} (hx : ∀ c, x c ∈ G.lieC)
    {c : LBond S} (hc : S.ef (cm c) ∈ ΩD) : zsum hG m hD x c = 0 := by
  rw [zsum_apply hG m hD x hc, RelativeAverage.piProj_self hG (hx c), sub_self, smul_zero]

variable (S) in
/-- **The compressed layer solve of `F = cinv π X` is the shifted inverse after `π`**, if `Q` maps the compressed forms
to `𝔤^c` and `Inv` is the inverse of `QFQ^* + Σ𝒵` on the functions on the layer bonds with both ends in `Ω_D`. -/
theorem layerInverse_eq_shifted_cinv (X : Module.End ℂ (Form1 N (SequenceAverages.N0 S))) (m : ℝ)
    (hD : GridDirichlet S hM hR ΩD) (U : Config N (SequenceAverages.N0 S))
    (hQ : ∀ (x : Form1 N (SequenceAverages.N0 S)) (c : LBond S),
      Qseq S (fun _ => True) logM U (piF1 hG (S.ef ⁻¹' ΩD) x) c ∈ G.lieC)
    (Inv : (LBond S → Mat) →L[ℂ] (LBond S → Mat))
    (hInv : IsInvOn (retainedLayerBonds S ΩD) (LinearMap.toContinuousLinearMap (Qseq S (fun _ => True) logM U ∘ₗ
      cinv (piF1 hG (S.ef ⁻¹' ΩD)) X ∘ₗ QseqStar S (fun _ => True) logM U) + zsum hG m hD) Inv)
    (ν : LBond S → Mat) :
    retainedLayerInverseL hG ΩD U (cinv (piF1 hG (S.ef ⁻¹' ΩD)) X) ν = Inv (projD hG S ν) := by
  set F := cinv (piF1 hG (S.ef ⁻¹' ΩD)) X
  set yF := LinearMap.toContinuousLinearMap (Qseq S (fun _ => True) logM U ∘ₗ F ∘ₗ QseqStar S (fun _ => True) logM U)
  -- `Y` has values in `𝔤^c`
  have hYmem : ∀ (v : LBond S → Mat) (c : LBond S), yF v c ∈ G.lieC := fun v c => by
    show Qseq S (fun _ => True) logM U (cinv (piF1 hG (S.ef ⁻¹' ΩD)) _ _) c ∈ G.lieC
    rw [CompressedInverse.cinv_apply]
    exact hQ _ c
  -- `Inv(1_SYx) = x` for `𝔤^c`-valued data `x` on the retained bonds
  have hback : ∀ x : LBond S → Mat, (∀ c, x c ∈ G.lieC) → (∀ c ∉ retainedLayerBonds S ΩD, x c = 0) →
      Inv (restrBonds (retainedLayerBonds S ΩD) (yF x)) = x := fun x hx h0 => by
    have hr : restrBonds (retainedLayerBonds S ΩD) x = x := funext fun c => by
      rw [restr_apply]
      split_ifs with hc
      · rfl
      · exact (h0 c hc).symm
    have hz : restrBonds (retainedLayerBonds S ΩD) ((yF + zsum hG m hD) x) =
        restrBonds (retainedLayerBonds S ΩD) (yF x) := funext fun c => by
      rw [restr_apply, restr_apply]
      split_ifs with hc
      · rw [ContinuousLinearMap.add_apply, Pi.add_apply, zsum_of_lieC hG m hD hx (cm_mem_of_retained hc), add_zero]
      · rfl
    have h := congrArg (fun T => T x) hInv.left
    simp only [ContinuousLinearMap.comp_apply] at h
    rw [hr, hz] at h
    exact h
  set ν' := fun p : retainedLayerBonds S ΩD => ν p.val
  set x := retainedLayerInverseL hG ΩD U F ν
  have hxeq : x = extendLayerData S (retainedLayerGreenSolve hG U F ν') :=
    funext fun c => retainedLayerInverseL_apply hG _ U F ν c
  have hxmem : ∀ c, x c ∈ G.lieC := fun c => by
    rw [hxeq]
    exact extendLayerData_mem_lieC _ (fun _ => retainedLayerUnscale_mem hG _ _) c
  have hx0 : ∀ c ∉ retainedLayerBonds S ΩD, x c = 0 := fun c hc => by
    rw [hxeq]
    exact extendLayerData_zero S _ hc
  -- the layer equation `πYx = πν`
  have hproj : ∀ c : retainedLayerBonds S ΩD,
      piProj hG (Qseq S (fun _ => True) logM U (F (QseqStar S (fun _ => True) logM U
        (extendLayerData S (retainedLayerGreenSolve hG U F ν')))) c.val) = piProj hG (ν' c) := by
    intro c
    refine retainedLayerGreenSolve_projected hG U F ν' ?_ c
    -- the scaled layer kernel is invertible
    rw [LinearMap.isUnit_iff_ker_eq_bot, LinearMap.ker_eq_bot']
    intro u hu
    set x' := extendLayerData S (retainedLayerUnscale hG u) with hx'def
    have hY0 : restrBonds (retainedLayerBonds S ΩD) (yF x') = 0 := funext fun b => by
      rw [restr_apply]
      split_ifs with hb
      · exact retainedLayerGreenKernel_solve hG U F (fun _ => 0)
          (fun _ => GaugeGroup.lie_subset_lieC G.zero_mem_lie) u
          (by
            have h0 : retainedLayerScale hG (fun _ : retainedLayerBonds S ΩD => (0 : Mat)) = 0 := by
              ext p; simp [retainedLayerScale, map_zero]
            rw [h0]; exact hu)
          (fun p => hYmem _ p.val) ⟨b, hb⟩
      · rfl
    have hx'0 : x' = 0 := by
      have h := hback x' (extendLayerData_mem_lieC _ (retainedLayerUnscale_mem hG u))
        (fun c hc => extendLayerData_zero S _ hc)
      rw [hY0, map_zero] at h
      exact h.symm
    ext p : 2
    have hc := congrFun hx'0 p.val
    rw [hx'def, extendLayerData_of_mem _ p.property] at hc
    change ((((p.val.ac ^ 3)⁻¹ : ℝ) : ℂ) • flat.symm ((u.ofLp p : lieCE hG) : EuclideanSpace ℂ (Fin N × Fin N))) = 0 at hc
    have hne : ((((p.val.ac ^ 3)⁻¹ : ℝ) : ℂ)) ≠ 0 := by
      have := p.val.ac_pos
      exact_mod_cast (inv_ne_zero (pow_ne_zero 3 this.ne'))
    have h2 := (smul_eq_zero.mp hc).resolve_left hne
    have h3 : ((u.ofLp p : lieCE hG) : _) = 0 := by
      simpa using congrArg flat h2
    simpa using h3
  -- `1_SYx = 1_Sπν`
  have hYx : restrBonds (retainedLayerBonds S ΩD) (yF x) =
      restrBonds (retainedLayerBonds S ΩD) (projD hG S ν) := funext fun c => by
    rw [restr_apply, restr_apply]
    split_ifs with hc
    · have h := hproj ⟨c, hc⟩
      rw [← hxeq] at h
      rw [projD_apply, ← RelativeAverage.piProj_self hG (hYmem x c)]
      exact h
    · rfl
  -- `Inv1_S = Inv`
  have hsupp : Inv (restrBonds (retainedLayerBonds S ΩD) (projD hG S ν)) = Inv (projD hG S ν) := by
    have hRR : (restrBonds (N := N) (retainedLayerBonds S ΩD)).comp (restrBonds (retainedLayerBonds S ΩD)) =
        restrBonds (retainedLayerBonds S ΩD) := (restr_restr subset_rfl).1
    have h : Inv.comp (restrBonds (retainedLayerBonds S ΩD)) = Inv := by
      conv_lhs => rw [hInv.supp]
      rw [ContinuousLinearMap.comp_assoc, ContinuousLinearMap.comp_assoc, hRR]
      exact hInv.supp.symm
    exact congrArg (fun T => T (projD hG S ν)) h
  rw [← hsupp, ← hYx]
  exact (hback x hxmem hx0).symm

variable (S) in
/-- **The compressed layer solve of `G` is the shifted inverse after `π`** (`layerInverse_eq_shifted_cinv` for the
operator `Δ_𝖺`). -/
theorem layerInverse_eq_shifted (m : ℝ) (hD : GridDirichlet S hM hR ΩD) (U : Config N (SequenceAverages.N0 S))
    (hQ : ∀ (x : Form1 N (SequenceAverages.N0 S)) (c : LBond S),
      Qseq S (fun _ => True) logM U (piF1 hG (S.ef ⁻¹' ΩD) x) c ∈ G.lieC)
    (Inv : (LBond S → Mat) →L[ℂ] (LBond S → Mat))
    (hInv : IsInvOn (retainedLayerBonds S ΩD) (yop S hG (S.ef ⁻¹' ΩD) U + zsum hG m hD) Inv) (ν : LBond S → Mat) :
    retainedLayerInverseL hG ΩD U
      (GsD S hG (fun _ => True) logM U 1 (S.ef ⁻¹' ΩD) (PairConcrete.aC_ne S)) ν = Inv (projD hG S ν) :=
  layerInverse_eq_shifted_cinv S hG (DeltaAD S hG (fun _ => True) logM U 1 (S.ef ⁻¹' ΩD) (PairConcrete.aC_ne S)) m hD U
    hQ Inv hInv ν

/-- **(UF1) `Q` maps the compressed forms to `𝔤^c` at the configurations of `thm:walks`** on a wide `Ω_D`: for `a_w`
below the number of `retained_landau_Qseq_complex_of_wide_regular` (which depends on `L` and `G` only). The
configuration equals `e^{iA}U₀`, `A` truncated to the sites near `Ω_D`, on the bonds of `Ω_D`, and `Q` reads no other
bond (`Qseq_local'`). -/
theorem hQ_of_walkConfig (hGc : IsClosed G.mats) (hconn : IsConnected (G.carrier : Set Matˣ)) (L : ℕ) (hL : 3 ≤ L) :
    ∃ a : ℝ, 0 < a ∧ ∀ S : SeqDom, S.L = L → 21 * S.L ≤ S.R →
      (∀ l, 4 * hS S + 4 ≤ MultiscaleAverages.nn (hS S) S.mT S.k l) →
      ∀ {ΩD : Set (Tor (ellT S.L S.mT))} [Fact (S.IsWide ΩD)],
      ∀ aw : ℝ, aw ≤ a → ∀ U : Config N (SequenceAverages.N0 S), WalkConfig G S ΩD aw U →
        ∀ (x : Form1 N (SequenceAverages.N0 S)) (c : LBond S),
          Qseq S (fun _ => True) logM U (piF1 hG (S.ef ⁻¹' ΩD) x) c ∈ G.lieC := by
  obtain ⟨a, ha, hmain⟩ := retained_landau_Qseq_complex_of_wide_regular G hGc hG hconn L hL
  refine ⟨a, ha, fun S hSL hR hn ΩD hW aw haw U hU x c => ?_⟩
  obtain ⟨U₀, α₀, A, α₁, hα₀, hU₀, hReg, hAl, hα₁, hRegA, hUeq, hsmall, -⟩ := hU
  have hRM : 2 * (S.L : ℝ) ≤ ((S.R * S.L ^ S.mM : ℕ) : ℝ) := by
    have h1 : S.R ≤ S.R * S.L ^ S.mM := Nat.le_mul_of_pos_right _ (pow_pos S.Lpos _)
    exact_mod_cast (show 2 * S.L ≤ S.R * S.L ^ S.mM by omega)
  have hΩ1 : ∀ y, S.ef y ∈ S.Ω 1 → y ∈ S.ef ⁻¹' ΩD := fun y hy =>
    (retained_landau_wide_domain_conditions ΩD hW.out).1 y y hy (by rw [dinf_self'']; exact Nat.zero_le _)
  have hV : Qseq S (fun _ => True) logM U =
      Qseq S (fun _ => True) logM (AverageHolo.moveC U₀ (truncD S (S.ef ⁻¹' ΩD) A)) :=
    Qseq_local' hRM hn hΩ1 (retained_landau_wide_domain_conditions ΩD hW.out).1 fun μ y hy _ => by
      simp only [AverageHolo.moveC, truncD, if_pos (mem_nearD_of_mem hy)]
      exact hUeq μ y (mem_nearD_of_mem hy)
  rw [hV]
  exact hmain S hSL hR hn (retained_landau_wide_domain_conditions ΩD hW.out).1 U₀ α₀ hα₀ hU₀ hReg A α₁ hα₁ hRegA (fun i y hy => hAl i y hy) (hsmall.trans haw)
    (piF1 hG (S.ef ⁻¹' ΩD) x) (fun i y => QLieC.piF1_mem hG _ x i y) c

/-- **`(QG₁Q^*)^{-1}` at `𝐉 = 0`**: `G₁ = G` there (`dirichletG1Operator_zero`). -/
theorem dirichletG1_zero (U : Config N (SequenceAverages.N0 S)) :
    dirichletG1 hG ΩD U 0 =
      GsD S hG (fun _ => True) logM U 1 (S.ef ⁻¹' ΩD) (PairConcrete.aC_ne S) := by
  rw [dirichletG1, dirichletG1Operator_zero hG S]
  rfl

/-- **The first term of the form at `𝐉 = 0`** (UF2): `firstOp(𝐔, 0)ν = (Y + Σ𝒵)^{-1}πν - a_c^{-2}ν(c)`. -/
theorem firstOp_zero_eq (S : SeqDom) (n : ℕ) {hM' : 12 ≤ (oldSeq S n).L ^ (oldSeq S n).mM}
    {hR' : 12 * (oldSeq S n).L ≤ (oldSeq S n).R} (m : ℝ) {ΩD : Set (Tor (ellT (oldSeq S n).L (oldSeq S n).mT))}
    (hD : GridDirichlet (oldSeq S n) hM' hR' ΩD) (U : Config N (SequenceAverages.N0 (oldSeq S n)))
    (hQ : ∀ (x : Form1 N (SequenceAverages.N0 (oldSeq S n))) (c : LBond (oldSeq S n)),
      Qseq (oldSeq S n) (fun _ => True) logM U (piF1 hG ((oldSeq S n).ef ⁻¹' ΩD) x) c ∈ G.lieC)
    (Inv : (LBond (oldSeq S n) → Mat) →L[ℂ] (LBond (oldSeq S n) → Mat))
    (hInv : IsInvOn (retainedLayerBonds (oldSeq S n) ΩD)
      (yop (oldSeq S n) hG ((oldSeq S n).ef ⁻¹' ΩD) U + zsum hG m hD) Inv) (ν : LBond (oldSeq S n) → Mat) :
    firstOp hG S n ΩD U 0 ν =
      Inv (projD hG (oldSeq S n) ν) - ConcretePairing.mulW (fun c : LBond (oldSeq S n) => (((c.ac : ℝ) : ℂ) ^ 2)⁻¹) ν := by
  change retainedLayerInverseL (S := oldSeq S n) hG ΩD U (dirichletG1 (S := oldSeq S n) hG ΩD U 0) ν - _ = _
  rw [dirichletG1_zero hG U, layerInverse_eq_shifted (oldSeq S n) hG m hD U hQ Inv hInv ν]

end WalkFamilies
end CoreLean

end
