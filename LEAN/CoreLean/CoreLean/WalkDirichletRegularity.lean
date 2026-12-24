module

public import CoreLean.WalkScalarDirichletFrame

@[expose] public section

/-! Wide-class regularity near the retained Dirichlet walk cubes. -/

namespace CoreLean
namespace WalkLocal

open Lattices WalkBridge PartitionUnity SmallFieldDecay SmallFieldBlocks SFBounds SFBox Set
  CompressedInverse
open scoped Matrix.Norms.L2Operator

variable {S : SeqDom} (hM : 12 ≤ S.L ^ S.mM) (hR : 12 * S.L ≤ S.R)
variable {ΩD : Set (Tor (ellT S.L S.mT))} (hD : GridDirichlet S hM hR ΩD)

/-- The fine sites of the regularity region of a Dirichlet domain. A layer
point within four fine spacings of the domain contributes a ball of radius
`20 M a_j` in its layer's units. -/
def dirichletRegularSites (S : SeqDom) (ΩD : Set (Tor (ellT S.L S.mT))) :
    Set (Site (SequenceAverages.N0 S)) :=
  {x | ∃ j ≤ S.k, ∃ y ∈ S.Γ j,
    (∃ v ∈ ΩD, dist y v ≤ 4 * sp S.L S.k 0) ∧ dist (S.ef x) y ≤ 20 * sM S j}

/-- Each retained walk cube has a site of its layer in the Dirichlet domain. -/
theorem site_of_dirichlet_walkCube (hwide : WideDom S (S.ef ⁻¹' ΩD))
    {q : (WalkBridge.toScales S hM hR).Idx} (hq : (toDomainsDirichlet S hM hR hD).InD q) :
    ∃ x : Site (SequenceAverages.N0 S), dist (S.ef x) (cubeC (S := S) hM hR (q := q)) ≤ sM S q.1 ∧
      S.ef x ∈ S.Γ q.1 ∧ S.ef x ∈ ΩD := by
  obtain ⟨ε, hΩ, hn, hΩD⟩ := hq
  obtain ⟨hG, hball, hmem⟩ := walk_gridCell hM hR q ε
  obtain ⟨x, hx, hxn⟩ := site_of_walk_gridCell hG (fun h => hn fun y hy => h ((hmem y).2 hy))
  have hxcell : S.ef x ∈ cell (sM S q.1)
      (qT (ellT S.L S.mT) (gc (WalkBridge.toScales S hM hR) q.1 q.2 ε)) := by
    rw [hx]
    exact mem_cell.2 (by rw [sub_self, norm_zero]; exact (div_pos (sM_pos q.1) two_pos).le)
  obtain ⟨y, hy⟩ := qT_surj _ (S.ef x)
  have hycell := (hmem y).1 (hy.symm ▸ hxcell)
  have hxj : S.ef x ∈ S.Ω q.1 := hy ▸ hΩ hycell
  have hxlat : S.ef x ∈ S.TL q.1 := by
    rw [hx]
    intro i
    obtain ⟨a, ha⟩ := hG i
    refine ⟨a * (S.L : ℤ) ^ S.mM, ?_⟩
    rw [ha]
    congr 1
    unfold sM
    push_cast
    ring
  refine ⟨x, Metric.mem_closedBall.1 (hball hxcell), ⟨⟨hxj, hxlat⟩, hxn⟩, ?_⟩
  by_cases hj : (q.1 : ℕ) = 0
  · exact hy ▸ hΩD hj hycell
  · exact hwide x x (S.Ω_anti (by omega) hxj) (by rw [dinf_self'' S]; omega)

/-- The lift of the enlarged retained cube lies in the region where the
manuscript requires regularity of the background gauge field. -/
theorem dirichlet_walk_box_subset (hwide : WideDom S (S.ef ⁻¹' ΩD))
    {q : (WalkBridge.toScales S hM hR).Idx} (hq : (toDomainsDirichlet S hM hR hD).InD q) :
    ∀ z ∈ Blocks.Box (cubeC0 hM hR q) (20 * S.L ^ S.mM * S.L ^ (q.1 : ℕ)),
      Blocks.proj z ∈ dirichletRegularSites S ΩD := by
  obtain ⟨x, hdist, hlayer, hret⟩ := site_of_dirichlet_walkCube hM hR hD hwide hq
  have hpos := sM_pos (S := S) q.1
  have hxQ : x ∈ tcube S q.1 (cubeC (S := S) hM hR (q := q)) 9 := by
    change dist (S.ef x) (cubeC (S := S) hM hR (q := q)) ≤ ((9 : ℝ) + 1) * sM S q.1
    linarith
  let z₀ := liftZ (cubeCI hM hR q) x
  have hsize : 2 * (9 + 1) * S.L ^ (S.mM + (q.1 : ℕ)) = 20 * S.L ^ S.mM * S.L ^ (q.1 : ℕ) := by
    rw [pow_add]
    ring
  have hz₀ : z₀ ∈ Blocks.Box (cubeC0 hM hR q) (20 * S.L ^ S.mM * S.L ^ (q.1 : ℕ)) := by
    rw [← hsize]
    exact (mem_tcube_iff hM hR q 9 x).1 hxQ
  refine fun z hz => ⟨q.1, Nat.lt_succ_iff.1 q.1.2, S.ef x, hlayer, ⟨S.ef x, hret, ?_⟩, ?_⟩
  · rw [dist_self]
    exact mul_nonneg (by norm_num) (sp_pos (k := S.k) S.Lpos 0).le
  have hzdist := (Blocks.dinf_proj_le (N := SequenceAverages.N0 S) z z₀).trans
    (Blocks.supZ_lt_of_box hz hz₀ (by have := S.Lpos; positivity)).le
  rw [show Blocks.proj z₀ = x from proj_liftZ _ _] at hzdist
  rw [dist_eq_norm, norm_emb_sub S.Lpos (SequenceAverages.N0_eq S)]
  unfold sM sp
  push_cast
  have hcast : (Blocks.dinf (Blocks.proj z) x : ℝ) ≤
      20 * (S.L : ℝ) ^ S.mM * (S.L : ℝ) ^ (q.1 : ℕ) := by
    exact_mod_cast hzdist
  calc
    _ ≤ (20 * (S.L : ℝ) ^ S.mM * (S.L : ℝ) ^ (q.1 : ℕ)) * eta S.L S.k :=
      mul_le_mul_of_nonneg_right hcast (eta_pos (k := S.k) S.Lpos).le
    _ = _ := by ring

variable {N : ℕ}
local notation "Mat" => Matrix (Fin N) (Fin N) ℂ

/-- Value and covariant difference bounds on the sites where the
perturbation of the background field is prescribed. -/
structure RegCovFieldOn (S : SeqDom) (E : Set (Site (SequenceAverages.N0 S)))
    (U₀ : Config N (SequenceAverages.N0 S)) (A : Form1 N (SequenceAverages.N0 S))
    (α : ℝ) : Prop where
  value : ∀ i μ x, x ∈ E → S.ef x ∈ S.Ω i → S.ef (x + unit _ μ) ∈ S.Ω i →
    (S.L : ℝ) ^ i * ‖A μ x‖ ≤ α
  difference : ∀ i μ ν x, x ∈ E → x + unit _ μ ∈ E → S.ef x ∈ S.Ω i →
    S.ef (x + unit _ μ) ∈ S.Ω i → S.ef (x + unit _ ν) ∈ S.Ω i →
    S.ef (x + unit _ μ + unit _ ν) ∈ S.Ω i →
    ((S.L : ℝ) ^ i) ^ 2 * ‖Ad (U₀ μ x) (A ν (x + unit _ μ)) - A ν x‖ ≤ α

/-- The perturbation `0` satisfies the value and covariant difference bounds with the constant
`0`, on every set of sites and at every background. -/
theorem regCovFieldOn_zero (E : Set (Site (SequenceAverages.N0 S)))
    (U₀ : Config N (SequenceAverages.N0 S)) : RegCovFieldOn S E U₀ 0 0 := by
  constructor <;> intros <;> simp [Ad]

/-- Zero extension preserves the scaled covariant bounds. A difference
straddling the region of extension can only occur at scale zero. At that
scale its norm is bounded by the untruncated value. -/
theorem regCovField_truncD (G : GaugeGroup N) {D : Set (Site (SequenceAverages.N0 S))}
    {U₀ : Config N (SequenceAverages.N0 S)} (hU₀ : LatticeKappa.IsGField G U₀)
    {A : Form1 N (SequenceAverages.N0 S)} {α : ℝ} (hα : 0 ≤ α) (hwide : WideDom S D)
    (hA : RegCovFieldOn S (nearD S D) U₀ A α) :
    RegCovFieldOn S Set.univ U₀ (truncD S D A) α := by
  have hΩ₀ (x : Site (SequenceAverages.N0 S)) : S.ef x ∈ S.Ω 0 := by rw [S.Ω_zero]; trivial
  have hnear (i : ℕ) (hi : 1 ≤ i) (x : Site (SequenceAverages.N0 S)) (hx : S.ef x ∈ S.Ω i) :
      x ∈ nearD S D :=
    mem_nearD_of_mem (hwide x x (S.Ω_anti hi hx) (by rw [dinf_self'' S]; omega))
  constructor
  · intro i μ x _ hx hxμ
    by_cases h : x ∈ nearD S D
    · rw [truncD_of_mem h]
      exact hA.value i μ x h hx hxμ
    · rw [truncD_of_not_mem h, norm_zero, mul_zero]
      exact hα
  · intro i μ ν x _ _ hx hxμ hxν hxμν
    rcases Nat.eq_zero_or_pos i with rfl | hi
    · simp only [pow_zero, one_pow, one_mul]
      by_cases h₁ : x ∈ nearD S D <;> by_cases h₂ : x + unit _ μ ∈ nearD S D
      · rw [truncD_of_mem h₁, truncD_of_mem h₂]
        simpa only [pow_zero, one_pow, one_mul] using hA.difference 0 μ ν x h₁ h₂ hx hxμ hxν hxμν
      · rw [truncD_of_mem h₁, truncD_of_not_mem h₂, show Ad (U₀ μ x) (0 : Mat) = 0 by simp [Ad],
          zero_sub, norm_neg]
        simpa only [pow_zero, one_mul] using hA.value 0 ν x h₁ hx hxν
      · rw [truncD_of_not_mem h₁, truncD_of_mem h₂, sub_zero,
          SmallPlaquettes.norm_Ad_unitary G (hU₀ μ x)]
        simpa only [pow_zero, one_mul] using hA.value 0 ν _ h₂ hxμ hxμν
      · simpa only [truncD_of_not_mem h₁, truncD_of_not_mem h₂,
          show Ad (U₀ μ x) (0 : Mat) = 0 by simp [Ad], sub_zero, norm_zero] using hα
    · have h₁ := hnear i hi x hx
      have h₂ := hnear i hi _ hxμ
      rw [truncD_of_mem h₁, truncD_of_mem h₂]
      exact hA.difference i μ ν x h₁ h₂ hx hxμ hxν hxμν

/-- The strict scalar remainder estimate and Neumann series with
wide-class regularity in the Dirichlet regularity region and covariant
perturbation bounds near the domain. -/
theorem scalar_dirichlet_series_of_boundary [NeZero N] (G : GaugeGroup N) (hGc : IsClosed G.mats)
    (hG : G.LieInput) (hconn : IsConnected (G.carrier : Set Matˣ)) (L : ℕ) (hL : 3 ≤ L) :
    ∃ m₀ m_w : ℕ, 2 ≤ m₀ ∧ ∃ a_w B : ℝ, 0 < a_w ∧ 0 ≤ B ∧
      ∀ (S : SeqDom) (hM : 12 ≤ S.L ^ S.mM) (hR : 12 * S.L ≤ S.R)
        {e m' : ℕ} (hme : m' + 1 ≤ e) (heM : e + 1 ≤ S.mM),
        S.L = L → m_w ≤ S.mM → 10 * S.L ^ S.mM < S.L ^ S.mT → 2 ≤ e →
        m₀ ≤ m' → 21 * L ≤ S.L ^ (e - m') →
        21 * (S.L : ℝ) * (S.L : ℝ) ^ S.mM ≤ ((S.R * S.L ^ S.mM : ℕ) : ℝ) →
        ∀ {ΩD : Set (Tor (ellT S.L S.mT))} (hD : GridDirichlet S hM hR ΩD),
          WideDom S (S.ef ⁻¹' ΩD) →
          ∀ (U₀ : Config N (SequenceAverages.N0 S)) (α₀ : ℝ), 0 ≤ α₀ →
            LatticeKappa.IsGField G U₀ →
            (S.toDomSeq).RegWide G S.mM U₀ α₀ (dirichletRegularSites S ΩD) →
            ∀ (A : Form1 N (SequenceAverages.N0 S)),
              (∀ μ x, x ∈ nearD S (S.ef ⁻¹' ΩD) → A μ x ∈ G.lieC) →
            ∀ α₁ : ℝ, 0 ≤ α₁ →
              RegCovFieldOn S (nearD S (S.ef ⁻¹' ΩD)) U₀ A α₁ →
            ∀ U : Config N (SequenceAverages.N0 S),
              (∀ μ x, x ∈ nearD S (S.ef ⁻¹' ΩD) → U μ x = expU (Complex.I • A μ x) * U₀ μ x) →
              (S.L : ℝ) ^ S.mM * α₀ + α₁ ≤ a_w →
              let Form := Site (SequenceAverages.N0 S) → Mat
              let P : Module.End ℂ Form := piD (S.ef ⁻¹' ΩD)
              let Δ := DeltaS S.toDomSeq U (Wf S U)
              let H := hCDir (N := N) S hM hR hD
              let Gq := fun q => cinv (piD (scalarCubeDir (S := S) hM hR hme heM hD q))
                (scalarCubeOp hM hR hme heM hD U q)
              let R := (P * WalksG.Rp Δ H Gq) * P
              ‖LinearMap.toContinuousLinearMap R‖ < 1 ∧
                IsUnit (ckern P Δ) ∧ (cinv P Δ =
                  WalksG.G0 H Gq *
                    ((∑' n : ℕ, LinearMap.toContinuousLinearMap R ^ n : Form →L[ℂ] Form) :
                      Module.End ℂ Form)) ∧ ScalarWalkBlockKernels hM hR hme heM hD U B := by
  obtain ⟨m₀, m_w, hm₀, a_w, B, ha_w, hB, hwalk⟩ :=
    scalar_dirichlet_series_of_wide_on G hGc hG hconn L hL
  refine ⟨m₀, m_w, hm₀, a_w, B, ha_w, hB, ?_⟩
  intro S hM hR e m' hme heM hSL hm hTor he hm' hRe hRM ΩD hD hwide
    U₀ α₀ hα₀ hU₀ hreg A hAc α₁ hα₁ hA U hU hsmall
  let A₀ := truncD S (S.ef ⁻¹' ΩD) A
  have hA₀ := regCovField_truncD G hU₀ hα₁ hwide hA
  have hA₀c (μ : Fin 4) (x : Site (SequenceAverages.N0 S)) : A₀ μ x ∈ G.lieC := by
    change truncD S (S.ef ⁻¹' ΩD) A μ x ∈ G.lieC
    by_cases hx : x ∈ nearD S (S.ef ⁻¹' ΩD)
    · rw [truncD_of_mem hx]
      exact hAc μ x hx
    · rw [truncD_of_not_mem hx]
      exact CoreLean.GaugeGroup.lie_subset_lieC G.zero_mem_lie
  refine hwalk S hM hR hme heM hSL hm hTor he hm' hRe hRM hD hwide
    (fun _ hq => dirichlet_walk_box_subset hM hR hD hwide hq) U₀ α₀ hα₀ hreg A₀ hA₀c α₁ hα₁
    (fun i μ x => hA₀.value i μ x (Set.mem_univ x))
    (fun i μ ν x => hA₀.difference i μ ν x (Set.mem_univ x) (Set.mem_univ _)) U ?_ hsmall
  intro μ x hx
  change U μ x = expU (Complex.I • truncD S (S.ef ⁻¹' ΩD) A μ x) * U₀ μ x
  rw [truncD_of_mem hx]
  exact hU μ x hx

end WalkLocal
end CoreLean
