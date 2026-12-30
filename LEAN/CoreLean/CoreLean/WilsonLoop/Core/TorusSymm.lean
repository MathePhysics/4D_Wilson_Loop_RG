module

public import CoreLean.PolTorusComplex
public import CoreLean.WilsonLoop.Core.NearTermSymm
public import CoreLean.WilsonLoop.Core.TorusCoefficients

/-!
# The symmetries of the coefficients of the torus

Core (`BALABAN_CORE.tex`), `prop:polarisation`(ii), for a family of which the total is covariant at the real data near `0` (`def:regular-terms`(iv)): the coefficients of the polarisation of the torus are covariant under the isometries of the lattice `T^{(j)}`, with the signs of the reversed bonds.

* `signedMove`: the action of an isometry on the complex data of the chart.
* `coeff_imageBond`: the covariance of the coefficients.
* `coeff_eq_polK`: the invariance under the translations.
* `polK_eq_rT`: the covariance of the kernel under the signed permutations.
-/

@[expose] public section

open Set Filter Topology Matrix
open scoped Matrix.Norms.L2Operator ComplexOrder

noncomputable section

namespace CoreLean.WilsonLoop

open Lattices SeqDom SequenceAverages SequenceIndex MultiscaleAverages RetainedSmallField RetainedGauge RetainedVariational Polarisation _root_.CoreLean.GaugeGroup

variable {N : ℕ} [NeZero N] {G : GaugeGroup N}

/-- The second derivative at `0` of a function composed with a linear isomorphism. -/
theorem iteratedFDeriv_two_comp_equiv {V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V] {f g : V → ℂ} (T : V ≃L[ℂ] V) (h : (fun Z ↦ f (T Z)) =ᶠ[𝓝 0] g) (B₁ B₂ : V) :
    iteratedFDeriv ℂ 2 f 0 ![T B₁, T B₂] = iteratedFDeriv ℂ 2 g 0 ![B₁, B₂] := by
  have h1 : f ∘ T =ᶠ[𝓝 0] g := h
  have h2 := (h1.filter_mono (nhdsWithin_le_nhds (s := univ))).iteratedFDerivWithin_eq (𝕜 := ℂ) h1.eq_of_nhds 2
  have h3 := T.iteratedFDerivWithin_comp_right f uniqueDiffOn_univ (x := 0) (mem_univ _) 2
  rw [preimage_univ, h2, map_zero, iteratedFDerivWithin_univ, iteratedFDerivWithin_univ] at h3
  rw [h3, ContinuousMultilinearMap.compContinuousLinearMap_apply]
  congr 1
  funext i
  fin_cases i <;> rfl

variable {S : SeqDom} {hG : G.LieInput} {Q : PairSetting hG S} {j : ℕ} {hj : j ≤ S.k} {m : ℕ}

/-- **The action of an isometry `h` of `T^{(j)}` on the complex data of the chart**: `(h_* Z)(b) = ε(b) Z(h⁻¹ b)`. -/
def signedMove (S : SeqDom) (Q : PairSetting hG S) (hj : j ≤ S.k) (hm : nn (hS S) S.mT S.k j = m) (h : LatticeSymm m) : (LBond (zoneT S Q univ j hj) → G.lieCSubmodule hG) ≃L[ℂ] (LBond (zoneT S Q univ j hj) → G.lieCSubmodule hG) :=
  ((LinearEquiv.funCongrLeft ℂ (G.lieCSubmodule hG) (zoneMove S Q hj hm h)).trans (LinearEquiv.piCongrRight fun b ↦ LinearEquiv.smulOfNeZero ℂ (G.lieCSubmodule hG) (((h.bondSign ((levelBondEquiv S Q hj hm).symm b) : ℝ) : ℂ)) (Complex.ofReal_ne_zero.2 (Units.ne_zero _)))).toContinuousLinearEquiv

theorem signedMove_apply (hm : nn (hS S) S.mT S.k j = m) (h : LatticeSymm m) (Z : LBond (zoneT S Q univ j hj) → G.lieCSubmodule hG) (b : LBond (zoneT S Q univ j hj)) :
    signedMove S Q hj hm h Z b = ((h.bondSign ((levelBondEquiv S Q hj hm).symm b) : ℝ) : ℂ) • Z (zoneMove S Q hj hm h b) := rfl

/-- The moved real data as data of the chart. -/
theorem zoneField_fieldEquiv_eq_signedMove (hm : nn (hS S) S.mT S.k j = m) (h : LatticeSymm m) (B : Fin 4 × Site m → LieSpace hG) : zoneField S Q hj hm (h.fieldEquiv (LieSpace hG) B) = signedMove S Q hj hm h (zoneField S Q hj hm B) := by
  funext b
  rw [signedMove_apply, zoneField_apply, zoneField_apply, LatticeSymm.fieldEquiv_apply, map_smul (LieSpace.toLieC hG)]
  simp only [zoneMove, Equiv.trans_apply, Equiv.symm_apply_apply, LatticeSymm.bondPerm_symm_apply]
  exact (Complex.coe_smul _ _).symm

/-- The field of a single bond is moved to that of the image of the bond. -/
theorem signedMove_single [DecidableEq (LBond (zoneT S Q univ j hj))] (hm : nn (hS S) S.mT S.k j = m) (h : LatticeSymm m) (b : Fin 4 × Site m) (Z : G.lieCSubmodule hG) :
    signedMove S Q hj hm h (Pi.single (levelBondEquiv S Q hj hm b) Z) = Pi.single (levelBondEquiv S Q hj hm (h.imageBond b)) (((h.dirSign b.1 : ℝ) : ℂ) • Z) := by
  have h1 : zoneMove S Q hj hm h (levelBondEquiv S Q hj hm (h.imageBond b)) = levelBondEquiv S Q hj hm b := by
    simp only [zoneMove, Equiv.trans_apply, Equiv.symm_apply_apply, LatticeSymm.bondPerm_symm_apply, LatticeSymm.preBond_imageBond]
  funext c
  rw [signedMove_apply]
  by_cases hc : c = levelBondEquiv S Q hj hm (h.imageBond b)
  · rw [hc, h1, Pi.single_eq_same, Pi.single_eq_same, Equiv.symm_apply_apply, LatticeSymm.bondSign_imageBond]
  · rw [Pi.single_eq_of_ne hc, Pi.single_eq_of_ne fun h2 ↦ hc ((zoneMove S Q hj hm h).injective (h2.trans h1.symm)), smul_zero]

/-- The function of the polarisation is holomorphic at the trivial data. -/
theorem HasNearBounds.analyticAt_polPhi {c : ZoneChart S Q univ j hj} {E : TermFamily (N := N) S} {r A κ δ : ℝ} (h : HasNearBounds c E r A κ δ) : AnalyticAt ℂ (polPhi S c E) 0 := by
  rw [polPhi_eq_sum]
  exact Finset.analyticAt_fun_sum _ fun y _ ↦ Finset.analyticAt_fun_sum _ fun X hX ↦ h.analyticAt y X hX 0 (by rw [norm_zero]; exact h.pos)

/-- **The covariance of the coefficients of the torus under an isometry** (Core `prop:polarisation`(ii)), if the function of the polarisation is invariant at the real data near `0`: `ε_b ε_{b'} P(h b, h b') = P(b, b')`. -/
theorem coeff_imageBond [CompactSpace G.carrier] [NeZero m] (hsimple : SimpleLie hG) (hm : nn (hS S) S.mT S.k j = m) {c : ZoneChart S Q univ j hj} {E : TermFamily (N := N) S} (han : AnalyticAt ℂ (polPhi S c E) 0) {P : LBond (zoneT S Q univ j hj) → LBond (zoneT S Q univ j hj) → ℂ}
    (hP : ∀ B₁ B₂, polForm S c E B₁ B₂ = ∑ b, ∑ b', P b b' * trace ((B₁ b : Matrix (Fin N) (Fin N) ℂ) * (B₂ b' : Matrix (Fin N) (Fin N) ℂ))) {h : LatticeSymm m}
    (hcov : ∀ᶠ B in 𝓝 (0 : Fin 4 × Site m → LieSpace hG), polPhi S c E (zoneField S Q hj hm (h.fieldEquiv (LieSpace hG) B)) = polPhi S c E (zoneField S Q hj hm B)) (b b' : Fin 4 × Site m) :
    ((h.dirSign b.1 : ℝ) : ℂ) * ((h.dirSign b'.1 : ℝ) : ℂ) * P (levelBondEquiv S Q hj hm (h.imageBond b)) (levelBondEquiv S Q hj hm (h.imageBond b')) = P (levelBondEquiv S Q hj hm b) (levelBondEquiv S Q hj hm b') := by
  classical
  obtain ⟨T, hT, hT0, -⟩ := exists_herm (G.lieCSubmodule hG) (fun X hX ↦ GaugeGroup.conjTranspose_mem_lieC hX) hsimple.2.choose_spec.1 fun h0 ↦ by
    obtain ⟨Y, -, hY⟩ := hsimple.2.choose_spec.2
    exact hY (by rw [h0, zero_mul, mul_zero, sub_zero])
  have htr : trace (T * Tᴴ) ≠ 0 := fun h ↦ hT0 (trace_mul_conjTranspose_self_eq_zero_iff.1 h)
  have h1 : (fun Z ↦ polPhi S c E (signedMove S Q hj hm h Z)) =ᶠ[𝓝 0] polPhi S c E :=
    eventuallyEq_of_zoneField hm (AnalyticAt.comp (g := polPhi S c E) (by rwa [map_zero]) ((signedMove S Q hj hm h).toContinuousLinearMap.analyticAt 0)) han (hcov.mono fun B hB ↦ by rwa [← zoneField_fieldEquiv_eq_signedMove])
  have h2 := iteratedFDeriv_two_comp_equiv (signedMove S Q hj hm h) h1 (Pi.single (levelBondEquiv S Q hj hm b) ⟨T, hT⟩) (Pi.single (levelBondEquiv S Q hj hm b') ⟨Tᴴ, GaugeGroup.conjTranspose_mem_lieC hT⟩)
  change polForm S c E _ _ = polForm S c E _ _ at h2
  rw [signedMove_single, signedMove_single, hP, hP, sum_sum_mul_trace_single, sum_sum_mul_trace_single] at h2
  have h3 : trace (((((h.dirSign b.1 : ℝ) : ℂ) • (⟨T, hT⟩ : G.lieCSubmodule hG) : G.lieCSubmodule hG) : Matrix (Fin N) (Fin N) ℂ) * ((((h.dirSign b'.1 : ℝ) : ℂ) • (⟨Tᴴ, GaugeGroup.conjTranspose_mem_lieC hT⟩ : G.lieCSubmodule hG) : G.lieCSubmodule hG) : Matrix (Fin N) (Fin N) ℂ)) = ((h.dirSign b.1 : ℝ) : ℂ) * ((h.dirSign b'.1 : ℝ) : ℂ) * trace (T * Tᴴ) := by
    rw [Submodule.coe_smul, Submodule.coe_smul, smul_mul_smul_comm, trace_smul, smul_eq_mul]
  rw [h3] at h2
  refine mul_right_cancel₀ htr ?_
  rw [← h2]
  ring

/-- **The coefficients are invariant under the translations** (Core `prop:polarisation`(ii)): they are the kernel `Π_{μν}(y - x)`. -/
theorem coeff_eq_polK [CompactSpace G.carrier] [NeZero m] (hsimple : SimpleLie hG) (hm : nn (hS S) S.mT S.k j = m) {c : ZoneChart S Q univ j hj} {E : TermFamily (N := N) S} (han : AnalyticAt ℂ (polPhi S c E) 0) {P : LBond (zoneT S Q univ j hj) → LBond (zoneT S Q univ j hj) → ℂ}
    (hP : ∀ B₁ B₂, polForm S c E B₁ B₂ = ∑ b, ∑ b', P b b' * trace ((B₁ b : Matrix (Fin N) (Fin N) ℂ) * (B₂ b' : Matrix (Fin N) (Fin N) ℂ)))
    (hcov : ∀ h : LatticeSymm m, ∀ᶠ B in 𝓝 (0 : Fin 4 × Site m → LieSpace hG), polPhi S c E (zoneField S Q hj hm (h.fieldEquiv (LieSpace hG) B)) = polPhi S c E (zoneField S Q hj hm B)) (μ ν : Fin 4) (x y : Site (nn (hS S) S.mT S.k j)) :
    P (zoneBond S Q hj x μ) (zoneBond S Q hj y ν) = polK S Q hj P μ ν (y - x) := by
  subst hm
  have h1 := coeff_imageBond hsimple rfl han hP (hcov (LatticeSymm.translation x)) (μ, 0) (ν, y - x)
  have h2 : ∀ (κ : Fin 4) (z : Site (nn (hS S) S.mT S.k j)), (LatticeSymm.translation x).imageBond (κ, z) = (κ, z + x) := fun κ z ↦ (if_pos rfl).trans (Prod.ext rfl (LatticeSymm.translation_site x z))
  rw [h2, h2, zero_add, sub_add_cancel, LatticeSymm.dirSign_of_sign _ rfl, LatticeSymm.dirSign_of_sign _ rfl, Units.val_one, Complex.ofReal_one, one_mul, one_mul] at h1
  exact h1

/-- **The covariance of the kernel under the signed permutations of the coordinates** (Core `prop:polarisation`(ii)), in the form of the moment theorem. -/
theorem polK_eq_rT [CompactSpace G.carrier] [NeZero m] (hsimple : SimpleLie hG) (hm : nn (hS S) S.mT S.k j = m) {c : ZoneChart S Q univ j hj} {E : TermFamily (N := N) S} (han : AnalyticAt ℂ (polPhi S c E) 0) {P : LBond (zoneT S Q univ j hj) → LBond (zoneT S Q univ j hj) → ℂ}
    (hP : ∀ B₁ B₂, polForm S c E B₁ B₂ = ∑ b, ∑ b', P b b' * trace ((B₁ b : Matrix (Fin N) (Fin N) ℂ) * (B₂ b' : Matrix (Fin N) (Fin N) ℂ)))
    (hcov : ∀ h : LatticeSymm m, ∀ᶠ B in 𝓝 (0 : Fin 4 × Site m → LieSpace hG), polPhi S c E (zoneField S Q hj hm (h.fieldEquiv (LieSpace hG) B)) = polPhi S c E (zoneField S Q hj hm B))
    {ε : Fin 4 → ℤ} (hε : IsSign ε) (π : Equiv.Perm (Fin 4)) (μ ν : Fin 4) (x : Site (nn (hS S) S.mT S.k j)) :
    polK S Q hj P μ ν x = (ε μ : ℂ) * (ε ν : ℂ) * polK S Q hj P (π μ) (π ν) (rT ε hε π (shiftv ε π μ ν) x) := by
  subst hm
  obtain ⟨h, hh⟩ : ∃ h : LatticeSymm (nn (hS S) S.mT S.k j), h = ⟨π, fun κ ↦ decide (ε κ = 1), if ε μ = 1 then 0 else Pi.single (π μ) 1⟩ := ⟨_, rfl⟩
  have hd : ∀ κ, ((h.dirSign κ : ℝ) : ℂ) = ε κ := fun κ ↦ by
    rcases hε κ with h1 | h1
    · rw [LatticeSymm.dirSign_of_sign _ (by rw [hh]; exact decide_eq_true h1), h1]; simp
    · rw [LatticeSymm.dirSign_of_not_sign _ (by rw [hh]; exact decide_eq_false (by rw [h1]; decide)), h1]; simp
  have he : ∀ κ, h.eps κ = (ε κ : ZMod (nn (hS S) S.mT S.k j)) := fun κ ↦ by
    rcases hε κ with h1 | h1 <;> rw [hh, LatticeSymm.eps, h1] <;> simp [h1]
  -- the images of the bonds at `0` and at `x`
  have h0 : h.imageBond (μ, 0) = (π μ, 0) := by
    refine Prod.ext (by rw [LatticeSymm.imageBond_fst, hh]) ?_
    funext i
    obtain ⟨κ, rfl⟩ := π.surjective i
    rcases hε μ with h1 | h1
    · have hs : h.sign μ = true := by rw [hh]; exact decide_eq_true h1
      rw [LatticeSymm.imageBond, if_pos hs]
      change h.site 0 (π κ) = 0
      rw [show π κ = h.perm κ by rw [hh], LatticeSymm.site_apply_perm, hh]
      simp [h1]
    · have hs : h.sign μ = false := by rw [hh]; exact decide_eq_false (by rw [h1]; decide)
      rw [LatticeSymm.imageBond, if_neg (by rw [hs]; decide)]
      change h.site (0 + unit _ μ) (π κ) = 0
      rw [show π κ = h.perm κ by rw [hh], LatticeSymm.site_apply_perm, he, hh]
      by_cases hκ : κ = μ
      · subst hκ; simp [h1, unit]
      · simp [h1, unit, Pi.single_eq_of_ne hκ, Pi.single_eq_of_ne (π.injective.ne hκ)]
  have hx : h.imageBond (ν, x) = (π ν, rT ε hε π (shiftv ε π μ ν) x) := by
    refine Prod.ext (by rw [LatticeSymm.imageBond_fst, hh]) ?_
    funext i
    obtain ⟨κ, rfl⟩ := π.surjective i
    have hr : rT ε hε π (shiftv ε π μ ν) x (π κ) = (ε κ : ZMod (nn (hS S) S.mT S.k j)) * x κ + (shiftv ε π μ ν (π κ) : ZMod (nn (hS S) S.mT S.k j)) := by
      change (ε (π.symm (π κ)) : ZMod _) * x (π.symm (π κ)) + _ = _
      rw [Equiv.symm_apply_apply]
    change _ = rT ε hε π (shiftv ε π μ ν) x (π κ)
    rw [hr]
    have hμs : h.shift (π κ) = (((if ε μ = 1 then 0 else Pi.single (π μ) 1 : Fin 4 → ℤ) (π κ) : ℤ) : ZMod (nn (hS S) S.mT S.k j)) := by
      rw [hh]
      rcases hε μ with h1 | h1
      · simp [h1]
      · by_cases hκ : π κ = π μ
        · rw [hκ]; simp [h1]
        · simp [h1, Pi.single_eq_of_ne hκ]
    rcases hε ν with h1 | h1
    · have hs : h.sign ν = true := by rw [hh]; exact decide_eq_true h1
      rw [LatticeSymm.imageBond, if_pos hs]
      change h.site x (π κ) = _
      rw [show π κ = h.perm κ by rw [hh], LatticeSymm.site_apply_perm, he, show h.perm κ = π κ by rw [hh], hμs]
      simp [shiftv, h1]
    · have hs : h.sign ν = false := by rw [hh]; exact decide_eq_false (by rw [h1]; decide)
      rw [LatticeSymm.imageBond, if_neg (by rw [hs]; decide)]
      change h.site (x + unit _ ν) (π κ) = _
      rw [show π κ = h.perm κ by rw [hh], LatticeSymm.site_apply_perm, he, show h.perm κ = π κ by rw [hh], hμs]
      by_cases hκ : κ = ν
      · subst hκ; simp [shiftv, h1, unit]; ring
      · simp [shiftv, h1, unit, Pi.single_eq_of_ne hκ, Pi.single_eq_of_ne (π.injective.ne hκ)]
  have h1 := coeff_imageBond hsimple rfl han hP (hcov h) (μ, 0) (ν, x)
  rw [h0, hx, hd, hd] at h1
  exact h1.symm

end CoreLean.WilsonLoop

end
