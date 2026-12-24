module

public import CoreLean.BlockFormDirichletGeom
public import CoreLean.BlockFormDirichletLattice
public import CoreLean.BlockFormEnergy

@[expose] public section

/-! The retained layer data of the Dirichlet block form and the support of its
test field. Only scale-zero bonds can be omitted from the Dirichlet data set. -/

namespace CoreLean
namespace BlockFormDirichlet

open Lattices SequenceIndex SequenceAverages SequenceOperators

variable (S : SeqDom) {N : ℕ}

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "Fine" => Site (SequenceAverages.N0 S)

/-- The positive layer bonds with both endpoints in the Dirichlet domain. -/
def retainedLayerBonds (ΩD : Set (Tor (ellT S.L S.mT))) : Set (LBond S) :=
  {c | c.1.2.1 ∈ ΩD ∧ S.bend c.scale c.1.2.1 c.1.2.2 ∈ ΩD}

noncomputable instance (ΩD : Set (Tor (ellT S.L S.mT))) :
    Fintype (retainedLayerBonds S ΩD) := Fintype.ofFinite _

/-- Every positive-scale layer bond survives the Dirichlet restriction. -/
theorem retained_of_scale_pos (ΩD : Set (Tor (ellT S.L S.mT)))
    (hRM : 2 * S.L ≤ S.R * S.L ^ S.mM)
    (hD : ∀ x ∈ S.Ω 1, ∀ z, dist z x ≤ 2 * sp S.L S.k 1 → z ∈ ΩD)
    (c : LBond S) (hj : 0 < c.scale) : c ∈ retainedLayerBonds S ΩD := by
  have hstep : c.1.2.1 + SequenceIndex.step S c.scale c.1.2.2 =
      S.bend c.scale c.1.2.1 c.1.2.2 := by
    dsimp only [SeqDom.bend]
    congr 1
    funext i
    simp [SequenceIndex.step, Pi.single_apply]
  have hk : c.scale ≤ S.k := c.property.1
  have hΩ : c.1.2.1 ∈ S.Ω c.scale ∨
      S.bend c.scale c.1.2.1 c.1.2.2 ∈ S.Ω c.scale := by
    rw [← hstep]
    exact c.property.2.2.1
  have hnear {x z : Tor (ellT S.L S.mT)} (hx : x ∈ S.Ω c.scale)
      (hz : dist z x ≤ sp S.L S.k c.scale) : z ∈ ΩD := by
    by_cases hj1 : c.scale = 1
    · rw [hj1] at hx hz
      exact hD x hx z (by linarith [sp_pos (k := S.k) S.Lpos 1])
    · have hprev := S.layer_bonds_i_two hRM hk hx
          (by linarith [sp_pos (k := S.k) S.Lpos c.scale] :
            dist z x ≤ 3 / 2 * sp S.L S.k c.scale)
      have hz' : z ∈ S.Ω 1 := S.Ω_anti (show 1 ≤ c.scale - 1 by omega) hprev
      exact hD z hz' z (by simpa using (sp_pos (k := S.k) S.Lpos 1).le)
  have hb := S.dist_bend c.scale c.1.2.1 c.1.2.2
  rcases hΩ with hx | hx
  · exact ⟨hnear hx (by simpa using (sp_pos (k := S.k) S.Lpos c.scale).le),
      hnear hx (by rwa [dist_comm])⟩
  · exact ⟨hnear hx hb, hnear hx (by simpa using (sp_pos (k := S.k) S.Lpos c.scale).le)⟩

/-- Zero extension of the Dirichlet layer data to the ambient layer pairing. -/
noncomputable def extendLayerData {ΩD : Set (Tor (ellT S.L S.mT))}
    (ν : retainedLayerBonds S ΩD → Mat) (c : LBond S) : Mat := by
  classical
  exact if hc : c ∈ retainedLayerBonds S ΩD then ν ⟨c, hc⟩ else 0

theorem extendLayerData_zero {ΩD : Set (Tor (ellT S.L S.mT))}
    (ν : retainedLayerBonds S ΩD → Mat) {c : LBond S} (hc : c ∉ retainedLayerBonds S ΩD) :
    extendLayerData S ν c = 0 := by
  classical
  simp [extendLayerData, hc]

theorem extendLayerData_mem_lie {ΩD : Set (Tor (ellT S.L S.mT))} {G : GaugeGroup N}
    (ν : retainedLayerBonds S ΩD → Mat) (hν : ∀ c, ν c ∈ G.lie) (c : LBond S) :
    extendLayerData S ν c ∈ G.lie := by
  classical
  unfold extendLayerData
  split
  · exact hν _
  · exact G.zero_mem_lie

theorem extendLayerData_weight {ΩD : Set (Tor (ellT S.L S.mT))}
    (ν : retainedLayerBonds S ΩD → Mat) :
    (∑ c : LBond S, c.ac ^ 6 * hs2 (extendLayerData S ν c)) =
      ∑ c : retainedLayerBonds S ΩD, c.val.ac ^ 6 * hs2 (ν c) := by
  classical
  calc
    _ = ∑ c ∈ Finset.univ.filter (· ∈ retainedLayerBonds S ΩD),
        c.ac ^ 6 * hs2 (extendLayerData S ν c) := by
      symm
      apply Finset.sum_subset (Finset.filter_subset _ _)
      intro c _ hc
      have hc' : c ∉ retainedLayerBonds S ΩD := by simpa using hc
      simp [extendLayerData, hc', hs2, ntr]
    _ = ∑ c : retainedLayerBonds S ΩD, c.val.ac ^ 6 * hs2 (extendLayerData S ν c.val) := by
      exact Finset.sum_subtype _ (fun c => by simp) _
    _ = _ := by
      apply Finset.sum_congr rfl
      intro c _
      simp [extendLayerData, c.property]

/-- The pairing with zero-extended data is the sum over the retained layer bonds. -/
theorem extendLayerData_pair {ΩD : Set (Tor (ellT S.L S.mT))}
    (ν : retainedLayerBonds S ΩD → Mat) (g : LBond S → Mat) :
    pairLB S N (extendLayerData S ν) g =
      ∑ c : retainedLayerBonds S ΩD, ((c.val.ac ^ 4 : ℝ) : ℂ) * ntr (ν c * g c.val) := by
  classical
  rw [show pairLB S N = ConcretePairing.wpair (fun c : LBond S => ((c.ac ^ 4 : ℝ) : ℂ)) from rfl,
    ConcretePairing.wpair_apply]
  calc
    _ = ∑ c ∈ Finset.univ.filter (· ∈ retainedLayerBonds S ΩD),
        ((c.ac ^ 4 : ℝ) : ℂ) * ntr (extendLayerData S ν c * g c) := by
      symm
      apply Finset.sum_subset (Finset.filter_subset _ _)
      intro c _ hc
      have hc' : c ∉ retainedLayerBonds S ΩD := by simpa using hc
      simp [extendLayerData_zero S ν hc', ntr]
    _ = ∑ c : retainedLayerBonds S ΩD,
        ((c.val.ac ^ 4 : ℝ) : ℂ) * ntr (extendLayerData S ν c.val * g c.val) :=
      Finset.sum_subtype _ (fun c => by simp) _
    _ = _ := by
      apply Finset.sum_congr rfl
      intro c _
      simp [extendLayerData, c.property]

/-- The one-step correction in the test field preserves Dirichlet data support.
The only rows outside the domain have scale zero, and the correction strictly
raises scale, so its entries in those rows vanish. -/
theorem test_correction_supported {ΩD : Set (Tor (ellT S.L S.mT))}
    (hRM : 2 * S.L ≤ S.R * S.L ^ S.mM)
    (hD : ∀ x ∈ S.Ω 1, ∀ z, dist z x ≤ 2 * sp S.L S.k 1 → z ∈ ΩD)
    (ν : LBond S → Mat) (hν : ∀ c ∉ retainedLayerBonds S ΩD, ν c = 0)
    (E₁ : LBond S → LBond S → Mat →ₗ[ℂ] Mat)
    (hE₁ : ∀ c c', c'.scale + 1 ≠ c.scale → E₁ c c' = 0)
    (c : LBond S) (hc : c ∉ retainedLayerBonds S ΩD) :
    ν c - ∑ c', E₁ c c' (ν c') = 0 := by
  have hj : c.scale = 0 := Nat.eq_zero_of_not_pos (fun hj =>
    hc (retained_of_scale_pos S ΩD hRM hD c hj))
  have hd : ∀ c', E₁ c c' = 0 := fun c' => hE₁ c c' (by omega)
  simp only [hν c hc, hd, LinearMap.zero_apply, Finset.sum_const_zero, sub_zero]

/-- A field assembled from Dirichlet layer data has the required fine-lattice bond
support. This applies to the transported bump field once its individual bump
supports are restricted to the Dirichlet domain. -/
theorem test_field_supported {ΩD : Set (Tor (ellT S.L S.mT))} (D : Set Fine)
    (ν : LBond S → Mat) (hν : ∀ c ∉ retainedLayerBonds S ΩD, ν c = 0)
    (A : LBond S → Fin 4 → Fine → Mat →ₗ[ℂ] Mat)
    (hA : ∀ c ∈ retainedLayerBonds S ΩD, ∀ i z, z ∉ bondsOf D i → A c i z = 0)
    (i : Fin 4) (z : Fine) (hz : z ∉ bondsOf D i) :
    ∑ c, A c i z (ν c) = 0 := by
  apply Finset.sum_eq_zero
  intro c _
  by_cases hc : c ∈ retainedLayerBonds S ΩD
  · rw [hA c hc i z hz, LinearMap.zero_apply]
  · rw [hν c hc, map_zero]

/-- Transported bump terms that preserve the real Lie algebra assemble to a real
test field fixed by the Dirichlet compression. -/
theorem test_field_compressed {ΩD : Set (Tor (ellT S.L S.mT))} {G : GaugeGroup N}
    (hG : G.LieInput) (D : Set Fine)
    (ν : LBond S → Mat) (hν : ∀ c ∉ retainedLayerBonds S ΩD, ν c = 0)
    (hνR : ∀ c, ν c ∈ G.lie)
    (A : LBond S → Fin 4 → Fine → Mat →ₗ[ℂ] Mat)
    (hA : ∀ c ∈ retainedLayerBonds S ΩD, ∀ i z, z ∉ bondsOf D i → A c i z = 0)
    (hAR : ∀ c i z X, X ∈ G.lie → A c i z X ∈ G.lie) :
    let f : Form1 N (SequenceAverages.N0 S) := fun i z => ∑ c, A c i z (ν c)
    (∀ i z, f i z ∈ G.lie) ∧ piF1 hG D f = f := by
  classical
  let f : Form1 N (SequenceAverages.N0 S) := fun i z => ∑ c, A c i z (ν c)
  have hf i z : f i z ∈ G.lie := by
    have hs (K : Finset (LBond S)) : (∑ c ∈ K, A c i z (ν c)) ∈ G.lie := by
      induction K using Finset.induction_on with
      | empty => simpa using G.zero_mem_lie
      | @insert c K hc ih =>
          rw [Finset.sum_insert hc]
          exact hG.add_mem _ (hAR c i z _ (hνR c)) _ ih
    exact hs Finset.univ
  refine ⟨hf, ?_⟩
  funext i z
  change (bondsOf D i).indicator (fun y => piProj hG (f i y)) z = f i z
  by_cases hz : z ∈ bondsOf D i
  · rw [Set.indicator_of_mem hz]
    exact RelativeAverage.piProj_self hG (GaugeGroup.lie_subset_lieC (hf i z))
  · have hval : f i z = 0 := test_field_supported S D ν hν A hA i z hz
    rw [Set.indicator_apply, if_neg hz, hval]

open scoped Matrix.Norms.L2Operator in
/-- The transported bump formula of the manuscript gives real, compressed fields
when the real bump coefficients vanish at the exterior bonds and their transports
are in the gauge group. -/
theorem transported_bump_test_field {ΩD : Set (Tor (ellT S.L S.mT))} {G : GaugeGroup N}
    (hG : G.LieInput) (D : Set Fine)
    (ν : LBond S → Mat) (hν : ∀ c ∉ retainedLayerBonds S ΩD, ν c = 0)
    (hνR : ∀ c, ν c ∈ G.lie)
    (φ : LBond S → Fin 4 → Fine → ℝ)
    (hφ : ∀ c ∈ retainedLayerBonds S ΩD, ∀ i z, z ∉ bondsOf D i → φ c i z = 0)
    (U : Config N (SequenceAverages.N0 S)) (hU : LatticeKappa.IsGField G U)
    (γ : LBond S → Fin 4 → Fine → List (Bond (SequenceAverages.N0 S))) :
    let f : Form1 N (SequenceAverages.N0 S) := fun i z =>
      ∑ c, (φ c i z : ℂ) • Ad (U.hol (γ c i z)) (ν c)
    (∀ i z, f i z ∈ G.lie) ∧ piF1 hG D f = f := by
  let A (c : LBond S) (i : Fin 4) (z : Fine) : Mat →ₗ[ℂ] Mat :=
    (φ c i z : ℂ) • (RelativeAverage.AdL (U.hol (γ c i z))).toLinearMap
  refine test_field_compressed S hG D ν hν hνR A ?_ ?_
  · intro c hc i z hz
    simp [A, hφ c hc i z hz]
  · intro c i z X hX
    exact G.smul_mem_lie (GaugeGroup.Ad_mem_lie (hU.hol_mem _) hX) _

section Energy

open ConcretePairing SFBounds PairConcrete SequenceSymmetry

variable [NeZero N] {G : GaugeGroup N} (hG : G.LieInput) (d : Data S N)

local notation "Δ" => DeltaAD S hG d.inN d.log d.U d.aa d.ΩD (aC_ne S)
local notation "B" => pairForm1 (aC S)
local notation "R" => RsD S hG d.inN d.log d.U d.aa d.ΩD
local notation "Q" => Qseq S d.inN d.log d.U

/-- The concrete compressed energy bound using the Hessian and test-field
estimates. The Dirichlet projection term is controlled by the unprojected
divergence, and the factor in the constraint energy is the layer weight. -/
theorem lattice_energy_of_test_field_bounds
    (hK0 : UnitG' S hG d) (hKM : UnitMD S hG d)
    (f : Form1 N (SequenceAverages.N0 S)) (hα : d.aa ≤ 1)
    (hQ : ∀ c, (Q f c).conjTranspose = Q f c)
    (hv : ∀ z, (Ds1L (aC S) d.U f z).conjTranspose = Ds1L (aC S) d.U f z)
    (hRv : ∀ z, (R (Ds1L (aC S) d.U f) z).conjTranspose = R (Ds1L (aC S) d.U f) z)
    {Cφ C₁ m m' curlSq curvature gradSq weightSq : ℝ}
    (hφ : 1 ≤ Cφ) (hC₁ : 0 ≤ C₁) (hm : 0 ≤ m)
    (hHess : (B (hessLin (aC S) hG (aC_ne S) d.U f) f).re = curlSq + curvature)
    (hcurl : curlSq ≤ 2 * gradSq) (hcurvature : |curvature| ≤ weightSq)
    (hdiv : (pairForm0 (aC S) (Ds1L (aC S) d.U f) (Ds1L (aC S) d.U f)).re ≤ 4 * gradSq)
    (havg : ∑ c : LBond S, c.ac ^ 2 * hs2 (Q f c) ≤ 9 / 4 * m)
    (hweight : weightSq ≤ 2 * Cφ ^ 2 * m') (hgrad : gradSq ≤ 128 * Cφ ^ 2 * m')
    (hcorrected : m' ≤ (1 + C₁) ^ 2 * m) :
    (B f (Δ f)).re ≤ 2 ^ 10 * Cφ ^ 2 * (1 + C₁) ^ 2 * m := by
  let v := Ds1L (aC S) d.U f
  let q := ∑ c : LBond S, c.ac ^ 2 * hs2 (Q f c)
  have hproj : (pairForm0 (aC S) (R v) v).re ≤ 4 * gradSq := by
    rw [pairForm0_symm (aC S) (R v) v]
    exact (dirichlet_projection_bounds S hG d hK0 hKM v hv hRv).2.trans hdiv
  have hq : 0 ≤ q := Finset.sum_nonneg fun c _ => mul_nonneg (sq_nonneg _) (hs2_nonneg _)
  have hT₃ : d.aa * q ≤ 9 / 4 * m := (mul_le_of_le_one_left hq hα).trans havg
  have hconstraint :
      ((d.aa : ℂ) * ∑ c : LBond S, (c.ac : ℂ) ^ 2 * ntr (Q f c * Q f c)).re =
        d.aa * q := by
    rw [Complex.re_ofReal_mul, Complex.re_sum]
    simp only [q, ← Complex.ofReal_pow, Complex.re_ofReal_mul,
      show ∀ c, (ntr (Q f c * Q f c)).re = hs2 (Q f c) from
        fun c => by rw [hs2, hQ c]]
  have henergy : (B f (Δ f)).re = curlSq + curvature +
      (pairForm0 (aC S) (R v) v).re + d.aa * q := by
    rw [lattice_energy_decomposition S hG d f, Complex.add_re, Complex.add_re,
      hHess, hconstraint]
  exact BlockForm.test_field_energy hφ hC₁ hm henergy hcurl hcurvature hproj hT₃
    hweight hgrad hcorrected

end Energy

end BlockFormDirichlet
end CoreLean

