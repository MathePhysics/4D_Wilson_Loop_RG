module

public import CoreLean.BlockInverseWalksFinal
public import CoreLean.UnitWalksStatement
public import CoreLean.RetainedLandauOperatorsComplexAverage

@[expose] public section

/-! # `lem:unit-form-walks`, (UF2): the first term of the form at the second entry zero

On the torus (`Ω_D = 𝕋`, every bond of the layers retained) and at `𝐉 = 0`, the operator `(QG₁Q^*)^{-1}` of the form
of the unit lattice (`firstOp`, built from the compressed layer solve `retainedLayerInverseL`) is the inverse of the
shifted operator `Y + Σ𝒵` of `lem:block-inverse-walks` composed with the projection `π` to `𝔤^c`, provided `Q` maps the
compressed forms to `𝔤^c`-valued data (`hQ`, at the pairs of `thm:walks` by
`retained_landau_Qseq_complex_of_wide_regular`).

* `layerInverse_eq_shifted`: `retainedLayerInverseL ν = (Y + Σ𝒵)^{-1}πν`. The scaled layer kernel is invertible: an
  element `u` of its kernel gives `𝔤^c`-valued data `x` with `Yx = 0` (`retainedLayerGreenKernel_solve`), hence
  `(Y + Σ𝒵)x = 0` (`Σ𝒵` vanishes on `𝔤^c`-valued data), hence `x = 0` and `u = 0`. The solve `x` of `ν` is
  `𝔤^c`-valued with `πYx = πν` (`retainedLayerGreenSolve_projected`), and `Yx` is `𝔤^c`-valued by `hQ`, so
  `(Y + Σ𝒵)x = πν`. -/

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

/-- `Σ𝒵` vanishes on `𝔤^c`-valued data. -/
lemma zsum_of_lieC (m : ℝ) (hD : GridDirichlet S hM hR (Set.univ : Set (Tor (ellT S.L S.mT))))
    {x : LBond S → Mat} (hx : ∀ c, x c ∈ G.lieC) : zsum hG m hD x = 0 := by
  funext c
  rw [zsum_apply hG m hD x (Set.mem_univ _), RelativeAverage.piProj_self hG (hx c), sub_self, smul_zero]
  rfl

variable (S) in
/-- **The compressed layer solve is the shifted inverse after `π`** on the torus, if `Q` maps the compressed forms to
`𝔤^c` and `Inv` is a left inverse of the shifted operator `Y + Σ𝒵`. -/
theorem layerInverse_eq_shifted (m : ℝ) (hD : GridDirichlet S hM hR (Set.univ : Set (Tor (ellT S.L S.mT))))
    (U : Config N (SequenceAverages.N0 S))
    (hQ : ∀ (x : Form1 N (SequenceAverages.N0 S)) (c : LBond S),
      Qseq S (fun _ => True) logM U (piF1 hG (S.ef ⁻¹' (Set.univ : Set (Tor (ellT S.L S.mT)))) x) c ∈ G.lieC)
    (Inv : (LBond S → Mat) →L[ℂ] (LBond S → Mat))
    (hInv : Inv.comp (yop S hG (S.ef ⁻¹' (Set.univ : Set (Tor (ellT S.L S.mT)))) U + zsum hG m hD) =
      ContinuousLinearMap.id ℂ _) (ν : LBond S → Mat) :
    retainedLayerInverseL hG (Set.univ : Set (Tor (ellT S.L S.mT))) U
      (GsD S hG (fun _ => True) logM U 1 (S.ef ⁻¹' (Set.univ : Set (Tor (ellT S.L S.mT)))) (PairConcrete.aC_ne S)) ν =
      Inv (projD hG S ν) := by
  set D := S.ef ⁻¹' (Set.univ : Set (Tor (ellT S.L S.mT)))
  set F := GsD S hG (fun _ => True) logM U 1 D (PairConcrete.aC_ne S)
  -- `Y` has values in `𝔤^c`
  have hYmem : ∀ (v : LBond S → Mat) (c : LBond S), yop S hG D U v c ∈ G.lieC := fun v c => by
    rw [yop_apply]
    show Qseq S (fun _ => True) logM U (cinv (piF1 hG D) _ _) c ∈ G.lieC
    rw [CompressedInverse.cinv_apply]
    exact hQ _ c
  -- `𝔤^c`-valued data annihilated by `Y` vanish
  have hinj : ∀ x : LBond S → Mat, (∀ c, x c ∈ G.lieC) → yop S hG D U x = 0 → x = 0 := fun x hx hY => by
    have h := congrArg (fun T => T x) hInv
    simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.add_apply, hY,
      zsum_of_lieC hG m hD hx, add_zero, map_zero, ContinuousLinearMap.id_apply] at h
    exact h.symm
  set ν' := fun p : retainedLayerBonds S (Set.univ : Set (Tor (ellT S.L S.mT))) => ν p.val
  set x := retainedLayerInverseL hG (Set.univ : Set (Tor (ellT S.L S.mT))) U F ν with hxdef
  have hxeq : x = extendLayerData S (retainedLayerGreenSolve hG U F ν') :=
    funext fun c => retainedLayerInverseL_apply hG _ U F ν c
  have hxmem : ∀ c, x c ∈ G.lieC := fun c => by
    rw [hxeq, extendLayerData_univ]
    exact retainedLayerUnscale_mem hG _ _
  -- the layer equation `πYx = πν`
  have hproj : ∀ c : retainedLayerBonds S (Set.univ : Set (Tor (ellT S.L S.mT))),
      piProj hG (Qseq S (fun _ => True) logM U (F (QseqStar S (fun _ => True) logM U
        (extendLayerData S (retainedLayerGreenSolve hG U F ν')))) c.val) = piProj hG (ν' c) := by
    intro c
    refine retainedLayerGreenSolve_projected hG U F ν' ?_ c
    -- the scaled layer kernel is invertible
    rw [LinearMap.isUnit_iff_ker_eq_bot, LinearMap.ker_eq_bot']
    intro u hu
    set x' := extendLayerData S (retainedLayerUnscale hG u) with hx'def
    have hx'mem : ∀ c, x' c ∈ G.lieC := fun c => by
      rw [hx'def, extendLayerData_univ]
      exact retainedLayerUnscale_mem hG u _
    have hY0 : yop S hG D U x' = 0 := by
      funext b
      have h := retainedLayerGreenKernel_solve hG U F (fun _ => 0) (fun _ => GaugeGroup.lie_subset_lieC G.zero_mem_lie) u
        (by
          have h0 : retainedLayerScale hG (fun _ : retainedLayerBonds S (Set.univ : Set (Tor (ellT S.L S.mT))) =>
              (0 : Mat)) = 0 := by
            ext p; simp [retainedLayerScale, map_zero]
          rw [h0]; exact hu)
        (fun p => by rw [← yop_apply]; exact hYmem _ p.val) ⟨b, mem_retained_univ b⟩
      rw [yop_apply]
      exact h
    have hx0 := hinj x' hx'mem hY0
    ext p : 2
    have hc := congrFun hx0 p.val
    rw [hx'def, extendLayerData_univ] at hc
    change ((((p.val.ac ^ 3)⁻¹ : ℝ) : ℂ) • flat.symm ((u.ofLp p : lieCE hG) : EuclideanSpace ℂ (Fin N × Fin N))) = 0 at hc
    have hne : ((((p.val.ac ^ 3)⁻¹ : ℝ) : ℂ)) ≠ 0 := by
      have := p.val.ac_pos
      exact_mod_cast (inv_ne_zero (pow_ne_zero 3 this.ne'))
    have h2 := (smul_eq_zero.mp hc).resolve_left hne
    have h3 : ((u.ofLp p : lieCE hG) : _) = 0 := by
      simpa using congrArg flat h2
    simpa using h3
  -- `Yx = πν`
  have hYx : yop S hG D U x = projD hG S ν := by
    funext c
    have h := hproj ⟨c, mem_retained_univ c⟩
    rw [← hxeq] at h
    rw [projD_apply, ← RelativeAverage.piProj_self hG (hYmem x c), yop_apply]
    exact h
  have h := congrArg (fun T => T x) hInv
  simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.add_apply, hYx,
    zsum_of_lieC hG m hD hxmem, add_zero, ContinuousLinearMap.id_apply] at h
  exact h.symm

/-- **(UF1) `Q` maps the compressed forms to `𝔤^c` at the configurations of `thm:walks` on the torus**: for `a_w`
below the number of `retained_landau_Qseq_complex_of_wide_regular` (which depends on `L` and `G` only). On the torus
`nearD = 𝕋`, so the configuration is `e^{iA}U₀` everywhere and equals the configuration of that theorem. -/
theorem hQ_of_walkConfig (hGc : IsClosed G.mats) (hconn : IsConnected (G.carrier : Set Matˣ)) (L : ℕ) (hL : 3 ≤ L) :
    ∃ a : ℝ, 0 < a ∧ ∀ S : SeqDom, S.L = L → 21 * S.L ≤ S.R →
      (∀ l, 4 * hS S + 4 ≤ MultiscaleAverages.nn (hS S) S.mT S.k l) →
      ∀ aw : ℝ, aw ≤ a → ∀ U : Config N (SequenceAverages.N0 S),
        WalkConfig G S (Set.univ : Set (Tor (ellT S.L S.mT))) aw U →
        ∀ (x : Form1 N (SequenceAverages.N0 S)) (c : LBond S),
          Qseq S (fun _ => True) logM U (piF1 hG (S.ef ⁻¹' (Set.univ : Set (Tor (ellT S.L S.mT)))) x) c ∈ G.lieC := by
  obtain ⟨a, ha, hmain⟩ := retained_landau_Qseq_complex_of_wide_regular G hGc hG hconn L hL
  refine ⟨a, ha, fun S hSL hR hn aw haw U hU x c => ?_⟩
  obtain ⟨U₀, α₀, A, α₁, hα₀, hU₀, hReg, hAl, hα₁, hRegA, hUeq, hsmall⟩ := hU
  have hnear : ∀ y : Site (SequenceAverages.N0 S), y ∈ nearD S (S.ef ⁻¹' (Set.univ : Set (Tor (ellT S.L S.mT)))) :=
    fun y => mem_nearD_of_mem (Set.mem_univ _)
  have hWide : WideDom S (S.ef ⁻¹' (Set.univ : Set (Tor (ellT S.L S.mT)))) := fun _ _ _ _ => Set.mem_univ _
  have hV : AverageHolo.moveC U₀ (truncD S (S.ef ⁻¹' (Set.univ : Set (Tor (ellT S.L S.mT)))) A) = U := by
    funext μ y
    simp only [AverageHolo.moveC, truncD, if_pos (hnear y)]
    exact (hUeq μ y (hnear y)).symm
  have h := hmain S hSL hR hn hWide U₀ α₀ hα₀ hU₀ hReg A α₁ hα₁ hRegA (fun i y _ => hAl i y (hnear y))
    (hsmall.trans haw) (piF1 hG (S.ef ⁻¹' (Set.univ : Set (Tor (ellT S.L S.mT)))) x)
    (fun i y => QLieC.piF1_mem hG _ x i y) c
  rw [hV] at h
  exact h

/-- **`(QG₁Q^*)^{-1}` at `𝐉 = 0` on the torus**: `G₁ = G` there (`dirichletG1Operator_zero`). -/
theorem dirichletG1_zero_univ (U : Config N (SequenceAverages.N0 S)) :
    dirichletG1 hG (Set.univ : Set (Tor (ellT S.L S.mT))) U 0 =
      GsD S hG (fun _ => True) logM U 1 (S.ef ⁻¹' (Set.univ : Set (Tor (ellT S.L S.mT)))) (PairConcrete.aC_ne S) := by
  rw [dirichletG1, dirichletG1Operator_zero hG S]
  rfl

/-- **The first term of the form at `𝐉 = 0` on the torus** (UF2): `firstOp(𝐔, 0)ν = (Y + Σ𝒵)^{-1}πν - a_c^{-2}ν(c)`. -/
theorem firstOp_zero_eq (S : SeqDom) (n : ℕ) {hM' : 12 ≤ (oldSeq S n).L ^ (oldSeq S n).mM}
    {hR' : 12 * (oldSeq S n).L ≤ (oldSeq S n).R} (m : ℝ)
    (hD : GridDirichlet (oldSeq S n) hM' hR' (Set.univ : Set (Tor (ellT (oldSeq S n).L (oldSeq S n).mT))))
    (U : Config N (SequenceAverages.N0 (oldSeq S n)))
    (hQ : ∀ (x : Form1 N (SequenceAverages.N0 (oldSeq S n))) (c : LBond (oldSeq S n)),
      Qseq (oldSeq S n) (fun _ => True) logM U
        (piF1 hG ((oldSeq S n).ef ⁻¹' (Set.univ : Set (Tor (ellT (oldSeq S n).L (oldSeq S n).mT)))) x) c ∈ G.lieC)
    (Inv : (LBond (oldSeq S n) → Mat) →L[ℂ] (LBond (oldSeq S n) → Mat))
    (hInv : Inv.comp (yop (oldSeq S n) hG
      ((oldSeq S n).ef ⁻¹' (Set.univ : Set (Tor (ellT (oldSeq S n).L (oldSeq S n).mT)))) U + zsum hG m hD) =
      ContinuousLinearMap.id ℂ _) (ν : LBond (oldSeq S n) → Mat) :
    firstOp hG S n (Set.univ : Set (Tor (ellT S.L S.mT))) U 0 ν =
      Inv (projD hG (oldSeq S n) ν) - ConcretePairing.mulW (fun c : LBond (oldSeq S n) => (((c.ac : ℝ) : ℂ) ^ 2)⁻¹) ν := by
  rw [firstOp, LinearMap.sub_apply]
  change retainedLayerInverseL (S := oldSeq S n) hG (Set.univ : Set (Tor (ellT (oldSeq S n).L (oldSeq S n).mT))) U
    (dirichletG1 (S := oldSeq S n) hG Set.univ U 0) ν - _ = _
  rw [dirichletG1_zero_univ hG U, layerInverse_eq_shifted (oldSeq S n) hG m hD U hQ Inv hInv ν]

end WalkFamilies
end CoreLean

end
