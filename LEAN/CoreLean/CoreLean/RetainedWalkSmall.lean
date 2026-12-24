module

public import CoreLean.WalkSmallThm
public import CoreLean.WalkDistance
public import CoreLean.WalkConstants
public import CoreLean.RetainedCubeSmallField

@[expose] public section

/-! The retained walk cubes and the averaging hypotheses of `lem:walk-small`. -/

namespace CoreLean.WalkLocal

open Lattices WalkBridge LatticeKappa BlockHolonomies SFBounds SmallFieldBlocks
  SmallFieldDecay SFBox LatticePaths RegularAverages
open scoped Matrix.Norms.L2Operator

noncomputable section

variable {S : SeqDom} {N : ℕ}
local notation "Fine" => Site (SequenceAverages.N0 S)
local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "M" => (S.L : ℝ) ^ S.mM
local notation "L" => (S.L : ℝ)

/-- The smallness threshold for a retained walk cube. -/
def retainedWalkThreshold (spacing cSF cAverage : ℝ) (N : ℕ) : ℝ :=
  min cSF (cAverage / (Real.sqrt N * spacing ^ 2)) / (40 * spacing ^ 3)

/-- Keep the prescribed perturbation on every bond having an end in the domain. -/
def retainedWalkForm (D : Set Fine) (A : Form1 N (SequenceAverages.N0 S)) :
    Form1 N (SequenceAverages.N0 S) :=
  open Classical in
  fun μ x => if x ∈ D ∨ x + unit _ μ ∈ D then A μ x else 0

/-- The plaquette and complex perturbation bounds on an averaging block. -/
structure RetainedWalkAverageData (G : GaugeGroup N) (U : Config N (SequenceAverages.N0 S))
    (A : Form1 N (SequenceAverages.N0 S)) (n : ℕ) (B : Set Fine)
    (plaquetteBound fieldBound limit : ℝ) : Prop where
  gauge : IsGField G U
  plaquettes : PlaqBoundHS U B (plaquetteBound / (L ^ n) ^ 2)
  field : ∀ μ x, x ∈ B → x + unit _ μ ∈ B →
    A μ x ∈ G.lieC ∧ L ^ n * ‖A μ x‖ ≤ fieldBound
  small : plaquetteBound + fieldBound ≤ limit

/-- The site and bond averaging hypotheses along the layers of one sequence. -/
structure RetainedWalkLayerData (G : GaugeGroup N) (U : Config N (SequenceAverages.N0 S))
    (A : Form1 N (SequenceAverages.N0 S)) (α₀ α₁ limit : ℝ) (Q : Set Fine)
    (layer : ℕ → Set (Tor (ellT S.L S.mT)))
    (layerBond : ℕ → Tor (ellT S.L S.mT) → Fin 4 → Prop) : Prop where
  sites : ∀ n y, y ∈ Q → S.ef y ∈ layer n →
    RetainedWalkAverageData G U A n (S.ef ⁻¹' S.Δy (n, S.ef y))
      (30 * Real.sqrt N * L ^ 3 * M * α₀) α₁ limit
  bonds : ∀ n y μ, y ∈ Q → S.bend n (S.ef y) μ ∈ S.ef '' Q →
    layerBond n (S.ef y) μ →
    RetainedWalkAverageData G U A n (S.ef ⁻¹' S.blocks n (S.ef y) μ)
      (30 * Real.sqrt N * L ^ 5 * M * α₀) (L * α₁) limit

/-- The smallness and averaging conclusions of `lem:walk-small`.

The two bounds in `SmallOn` use half of the manuscript constants. Adding the
value and difference bounds yields the smallness in the manuscript's sum norm. -/
structure RetainedWalkSmallConclusion (hM : 12 ≤ S.L ^ S.mM) (hR : 12 * S.L ≤ S.R)
    {e m' : ℕ} (hme : m' + 1 ≤ e) (heM : e + 1 ≤ S.mM)
    {ΩD : Set (Tor (ellT S.L S.mT))} (hD : GridDirichlet S hM hR ΩD)
    (G : GaugeGroup N) (U₀ : Config N (SequenceAverages.N0 S))
    (A : Form1 N (SequenceAverages.N0 S)) (α₀ α₁ cSF cAverage : ℝ) : Prop where
  smallnessLimit : 40 * L ^ 3 * M * α₀ + 2 * L ^ 2 * α₁ ≤ cSF
  cubes : ∀ q, (toDomainsDirichlet S hM hR hD).InD q →
    let Q := tcube S q.1 (cubeC hM hR (q := q)) 9
    let U : Config N (SequenceAverages.N0 S) := fun μ x =>
      expU (Complex.I • A μ x) * U₀ μ x
    Q ⊆ dirichletRegularSites S ΩD ∧
      SmallOn G S q.1 Q U (20 * L ^ 3 * M * α₀) (L ^ 2 * α₁) ∧
      RetainedWalkLayerData G U₀ A α₀ α₁ cAverage Q S.Γ S.IsLayerBond ∧
      ∀ q' (hq' : (toDomainsDirichlet S hM hR hD).InD q') r, r ≤ 4 →
        let T := (cubeLoc hM hR hme heM (r := r) (inD_of_inDdir S hM hR hD hq')).toSeqDom
        RetainedWalkLayerData G U₀ A α₀ α₁ cAverage Q T.Γ T.IsLayerBond

private theorem near_of_retained_bond {D : Set Fine} {μ : Fin 4} {x : Fine}
    (hx : x ∈ D ∨ x + unit _ μ ∈ D) : x ∈ nearD S D := by
  rcases hx with hx | hx
  · exact mem_nearD_of_mem hx
  · exact ⟨_, hx, by rw [Blocks.dinf_comm]; exact dinf_add_unit x μ⟩

/-- The endpoint extension agrees with the collar extension when the
perturbation vanishes on the collar bonds disjoint from the domain. -/
theorem retainedWalkForm_eq_truncD {D : Set Fine} {A : Form1 N (SequenceAverages.N0 S)}
    (hA : ∀ μ x, x ∈ nearD S D → x ∉ D → x + unit _ μ ∉ D → A μ x = 0) :
    retainedWalkForm (S := S) D A = truncD S D A := by
  classical
  funext μ x
  by_cases hx : x ∈ D ∨ x + unit _ μ ∈ D
  · simp [retainedWalkForm, truncD, hx, near_of_retained_bond hx]
  · by_cases hn : x ∈ nearD S D
    · have hzero := hA μ x hn (fun h => hx (Or.inl h)) (fun h => hx (Or.inr h))
      simp [retainedWalkForm, truncD, hx, hn, hzero]
    · simp [retainedWalkForm, truncD, hx, hn]

/-- The endpoint-based zero extension preserves both scaled covariant bounds. -/
theorem retainedWalkForm_regular (G : GaugeGroup N) {D : Set Fine}
    {U₀ : Config N (SequenceAverages.N0 S)} (hU₀ : IsGField G U₀)
    {A : Form1 N (SequenceAverages.N0 S)} {α : ℝ} (hα : 0 ≤ α)
    (hwide : WideDom S D) (hA : RegCovFieldOn S (nearD S D) U₀ A α) :
    RegCovFieldOn S Set.univ U₀ (retainedWalkForm (S := S) D A) α := by
  classical
  have hinside {i : ℕ} (hi : 1 ≤ i) {x : Fine} (hx : S.ef x ∈ S.Ω i) : x ∈ D :=
    (hwide.hwide x (S.Ω_anti hi hx)).1
  constructor
  · intro i μ x _ hx hxμ
    by_cases h : x ∈ D ∨ x + unit _ μ ∈ D
    · simpa [retainedWalkForm, h] using hA.value i μ x (near_of_retained_bond h) hx hxμ
    · simpa [retainedWalkForm, h] using hα
  · intro i μ ν x _ _ hx hxμ hxν hxμν
    rcases Nat.eq_zero_or_pos i with rfl | hi
    · have hzero : Ad (U₀ μ x) (0 : Mat) = 0 := by simp [Ad]
      by_cases h₁ : x ∈ D ∨ x + unit _ ν ∈ D <;>
        by_cases h₂ : x + unit _ μ ∈ D ∨ x + unit _ μ + unit _ ν ∈ D
      · simpa [retainedWalkForm, h₁, h₂] using
          hA.difference 0 μ ν x (near_of_retained_bond h₁) (near_of_retained_bond h₂)
            hx hxμ hxν hxμν
      · simpa [retainedWalkForm, h₁, h₂, hzero] using
          hA.value 0 ν x (near_of_retained_bond h₁) hx hxν
      · simpa [retainedWalkForm, h₁, h₂, SmallPlaquettes.norm_Ad_unitary G (hU₀ μ x)] using
          hA.value 0 ν (x + unit _ μ) (near_of_retained_bond h₂) hxμ hxμν
      · simpa [retainedWalkForm, h₁, h₂, hzero] using hα
    · have h₁ := hinside hi hx
      have h₂ := hinside hi hxμ
      simpa [retainedWalkForm, h₁, h₂] using
        hA.difference i μ ν x (mem_nearD_of_mem h₁) (mem_nearD_of_mem h₂) hx hxμ hxν hxμν

private theorem retainedWalkForm_lieC (G : GaugeGroup N) {D : Set Fine}
    {A : Form1 N (SequenceAverages.N0 S)} (hA : ∀ μ x, x ∈ nearD S D → A μ x ∈ G.lieC)
    (μ : Fin 4) (x : Fine) : retainedWalkForm (S := S) D A μ x ∈ G.lieC := by
  classical
  by_cases h : x ∈ D ∨ x + unit _ μ ∈ D
  · simpa [retainedWalkForm, h] using hA μ x (near_of_retained_bond h)
  · simpa [retainedWalkForm, h] using GaugeGroup.lie_subset_lieC (G := G) G.zero_mem_lie

private theorem retainedWalk_cube [NeZero N]
    (hM : 12 ≤ S.L ^ S.mM) (hR : 12 * S.L ≤ S.R) (hT : 10 * S.L ^ S.mM < S.L ^ S.mT)
    (hRM : 21 * L * M ≤ ((S.R * S.L ^ S.mM : ℕ) : ℝ))
    {ΩD : Set (Tor (ellT S.L S.mT))} (hD : GridDirichlet S hM hR ΩD)
    (hwide : WideDom S (S.ef ⁻¹' ΩD))
    {G : GaugeGroup N} {U₀ : Config N (SequenceAverages.N0 S)}
    {α₀ α₁ : ℝ} (hα₀ : 0 ≤ α₀) (hα₁ : 0 ≤ α₁)
    (hReg : S.toDomSeq.RegWide G S.mM U₀ α₀ (dirichletRegularSites S ΩD))
    {A : Form1 N (SequenceAverages.N0 S)} (hA : ∀ μ x, A μ x ∈ G.lieC)
    (hCov : RegCovFieldOn S Set.univ U₀ A α₁)
    {q : (toScales S hM hR).Idx} (hq : (toDomainsDirichlet S hM hR hD).InD q) :
    let Q := tcube S q.1 (cubeC hM hR (q := q)) 9
    let U : Config N (SequenceAverages.N0 S) := fun μ x => expU (Complex.I • A μ x) * U₀ μ x
    Q ⊆ dirichletRegularSites S ΩD ∧ SmallOn G S q.1 Q U (20 * L ^ 3 * M * α₀) (L ^ 2 * α₁) := by
  dsimp only
  have hbox := dirichlet_walk_box_subset hM hR hD hwide hq
  constructor
  · intro x hx
    have hlift := (mem_tcube_iff hM hR q 9 x).1 hx
    have hsize : 2 * (9 + 1) * S.L ^ (S.mM + (q.1 : ℕ)) = 20 * S.L ^ S.mM * S.L ^ (q.1 : ℕ) := by
      rw [pow_add]
      ring
    rw [hsize] at hlift
    simpa [proj_liftZ] using hbox _ hlift
  · have hsmall := walk_small_on_region hM hR hT hRM hα₀ hReg hA hα₁
      (fun i μ x => hCov.value i μ x (Set.mem_univ x))
      (fun i μ ν x => hCov.difference i μ ν x (Set.mem_univ x) (Set.mem_univ _))
      (fun μ x => expU (Complex.I • A μ x) * U₀ μ x) (fun _ _ => rfl)
      (inD_of_inDdir S hM hR hD hq) hbox
    simpa [pow_add, mul_comm, mul_left_comm, mul_assoc] using hsmall

private theorem one_le_sqrt_rank [NeZero N] : 1 ≤ Real.sqrt (N : ℝ) := by
  have hn : (1 : ℝ) ≤ N := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr (NeZero.ne N)
  exact (Real.le_sqrt (by norm_num) (by positivity)).2 (by simpa using hn)

private theorem retainedWalk_budgets [NeZero N] {α₀ α₁ cSF cAverage : ℝ}
    (hα₀ : 0 ≤ α₀) (hα₁ : 0 ≤ α₁) (hcSF : cSF ≤ 1 / (32 * L))
    (hsmall : M * α₀ + α₁ ≤ retainedWalkThreshold L cSF cAverage N) :
    40 * L ^ 3 * M * α₀ + 2 * L ^ 2 * α₁ ≤ cSF ∧
      320 * L * M * α₀ ≤ 1 ∧
      30 * Real.sqrt N * L ^ 3 * M * α₀ + α₁ ≤ cAverage ∧
      30 * Real.sqrt N * L ^ 5 * M * α₀ + L * α₁ ≤ cAverage := by
  have hL3 : (3 : ℝ) ≤ L := by exact_mod_cast S.three_le_L
  have hL : 1 ≤ L := by linarith
  have hLp : 0 < L := by positivity
  have hN := one_le_sqrt_rank (N := N)
  have hMN : 0 ≤ M * α₀ := by positivity
  have hmass : 0 ≤ M * α₀ + α₁ := by positivity
  have hbound := (le_div_iff₀ (by positivity : 0 < 40 * L ^ 3)).1 hsmall
  have hSF : 40 * L ^ 3 * (M * α₀ + α₁) ≤ cSF := by
    rw [mul_comm]
    exact hbound.trans (min_le_left _ _)
  have hAvg : 40 * Real.sqrt N * L ^ 5 * (M * α₀ + α₁) ≤ cAverage := by
    have h := (le_div_iff₀ (by positivity : 0 < Real.sqrt N * L ^ 2)).1
      (hbound.trans (min_le_right _ _))
    convert h using 1
    ring
  have hL2 : L ^ 2 ≥ 9 := by nlinarith [sq_nonneg (L - 3)]
  have h320 : 320 * L ≤ 40 * L ^ 3 := by nlinarith [mul_le_mul_of_nonneg_right hL2 hLp.le]
  have hAvg₁ : L ≤ 30 * Real.sqrt N * L ^ 5 := by
    have hg : L ≤ L ^ 5 := le_self_pow₀ hL (by decide)
    have hscale : 1 ≤ 30 * Real.sqrt N := by linarith
    exact hg.trans (le_mul_of_one_le_left (by positivity) hscale)
  refine ⟨(WalkConstants.walk_small_total L M α₀ α₁ _ hL (by positivity) hα₀ hα₁ hsmall).trans ?_,
    ?_, ?_, ?_⟩
  · exact (mul_div_cancel₀ _ (by positivity : 40 * L ^ 3 ≠ 0)).le.trans (min_le_left _ _)
  · calc
      _ ≤ (40 * L ^ 3) * (M * α₀) := by simpa [mul_assoc] using mul_le_mul_of_nonneg_right h320 hMN
      _ ≤ 40 * L ^ 3 * (M * α₀ + α₁) := by gcongr; linarith
      _ ≤ cSF := hSF
      _ ≤ 1 / (32 * L) := hcSF
      _ ≤ 1 := (div_le_iff₀ (by positivity)).mpr (by linarith)
  · calc
      _ ≤ 30 * Real.sqrt N * L ^ 5 * M * α₀ + L * α₁ := by
        gcongr
        · decide
        · exact le_mul_of_one_le_left hα₁ hL
      _ ≤ 30 * Real.sqrt N * L ^ 5 * (M * α₀ + α₁) := by
        rw [mul_add]
        simpa [mul_assoc] using add_le_add_right (mul_le_mul_of_nonneg_right hAvg₁ hα₁)
          (30 * Real.sqrt N * L ^ 5 * M * α₀)
      _ ≤ 40 * Real.sqrt N * L ^ 5 * (M * α₀ + α₁) := by gcongr; norm_num
      _ ≤ cAverage := hAvg
  · calc
      _ ≤ 30 * Real.sqrt N * L ^ 5 * (M * α₀ + α₁) := by
        rw [mul_add]
        simpa [mul_assoc] using add_le_add_right (mul_le_mul_of_nonneg_right hAvg₁ hα₁)
          (30 * Real.sqrt N * L ^ 5 * M * α₀)
      _ ≤ 40 * Real.sqrt N * L ^ 5 * (M * α₀ + α₁) := by gcongr; norm_num
      _ ≤ cAverage := hAvg

private theorem eq_of_mem_zero_block (y : Fine) {x : Fine}
    (hx : S.ef x ∈ S.Δy (0, S.ef y)) : x = y := by
  obtain ⟨z, _, hu⟩ := S.unique_cell (Nat.zero_le _) (S.ef_mem_TL0 x)
  have hxx : S.ef x ∈ Δ S.L S.k S.mT 0 (S.ef x) := by
    apply mem_cell.2
    rw [sub_self, norm_zero]
    exact div_nonneg (sp_pos S.Lpos 0).le (by norm_num)
  exact emb_injective S.Lpos (SequenceAverages.N0_eq S)
    ((hu _ ⟨S.ef_mem_TL0 x, hxx⟩).trans (hu _ ⟨S.ef_mem_TL0 y, (S.mem_Δy.mp hx).1⟩).symm)

private theorem plaqBound_of_two_sites (U : Config N (SequenceAverages.N0 S))
    {B : Set Fine} {β : ℝ} (hβ : 0 ≤ β) (y z : Fine) (hB : ∀ x ∈ B, x = y ∨ x = z) :
    PlaqBoundHS U B β := by
  have hf : 1 < SequenceAverages.N0 S := by
    rw [SequenceAverages.N0_eq]
    have := Nat.one_le_pow (S.mT + S.k) S.L S.Lpos
    omega
  intro μ ν x hx
  by_cases hm : μ = ν
  · subst ν
    simpa [plaq_self, CoreLean.SupportCont.hs_zero] using hβ
  · have he : x + unit _ μ ≠ x + unit _ ν := by
      intro h
      have : Fact (1 < SequenceAverages.N0 S) := ⟨hf⟩
      have heval := congrFun (add_left_cancel h) μ
      simp [unit, hm] at heval
    have hμ := add_unit_ne hf x μ
    have hν := add_unit_ne hf x ν
    rcases hB x hx.1 with hx₀ | hx₀
    · have hy := (hB _ hx.2.1).resolve_left (hx₀ ▸ hμ)
      have hz := (hB _ hx.2.2.1).resolve_left (hx₀ ▸ hν)
      exact (he (hy.trans hz.symm)).elim
    · have hy := (hB _ hx.2.1).resolve_right (hx₀ ▸ hμ)
      have hz := (hB _ hx.2.2.1).resolve_right (hx₀ ▸ hν)
      exact (he (hy.trans hz.symm)).elim

private theorem retainedWalk_plaquette_bound [NeZero N]
    {ΩD : Set (Tor (ellT S.L S.mT))} {G : GaugeGroup N} {U : Config N (SequenceAverages.N0 S)}
    {α₀ : ℝ} (hα₀ : 0 ≤ α₀) (h320 : 320 * L * M * α₀ ≤ 1)
    (hwide : WideDom S (S.ef ⁻¹' ΩD))
    (hRM : 21 * L * M ≤ ((S.R * S.L ^ S.mM : ℕ) : ℝ))
    (hReg : S.toDomSeq.RegWide G S.mM U α₀ (dirichletRegularSites S ΩD))
    {i : ℕ} {B : Set Fine} (hB : ∀ x ∈ B, S.ef x ∈ S.Ω i)
    (hnear : B ⊆ nearD S (S.ef ⁻¹' ΩD)) :
    PlaqBoundHS U B (30 * L ^ 3 * M * α₀ / (L ^ i) ^ 2) := by
  intro μ ν x hx
  exact wide_plaquettes_retained hwide hRM hα₀ h320 hReg μ ν
    ⟨hB _ hx.1, hB _ hx.2.1, hB _ hx.2.2.1, hB _ hx.2.2.2⟩
    ⟨hnear hx.1, hnear hx.2.1, hnear hx.2.2.1, hnear hx.2.2.2⟩

private theorem retainedWalk_average_at_scale [NeZero N]
    {G : GaugeGroup N} {U : Config N (SequenceAverages.N0 S)} (hU : IsGField G U)
    {A : Form1 N (SequenceAverages.N0 S)} (hA : ∀ μ x, A μ x ∈ G.lieC)
    {α₀ α₁ limit gain : ℝ} (hα₀ : 0 ≤ α₀)
    (hCov : RegCovFieldOn S Set.univ U A α₁)
    {i n : ℕ} {B : Set Fine} (hB : ∀ x ∈ B, S.ef x ∈ S.Ω i)
    (hP : PlaqBoundHS U B (30 * L ^ 3 * M * α₀ / (L ^ i) ^ 2))
    (hscale : L ^ n ≤ gain * L ^ i)
    (hbudget : 30 * Real.sqrt N * L ^ 3 * M * α₀ * gain ^ 2 + gain * α₁ ≤ limit) :
    RetainedWalkAverageData G U A n B
      (30 * Real.sqrt N * L ^ 3 * M * α₀ * gain ^ 2) (gain * α₁) limit := by
  have hLp : 0 < L := by exact_mod_cast S.Lpos
  have hgain : 0 ≤ gain := by
    by_contra! h
    have hh := mul_neg_of_neg_of_pos h (pow_pos hLp i)
    exact (not_lt_of_ge ((pow_pos hLp n).le.trans hscale)) hh
  refine ⟨hU, ?_, ?_, hbudget⟩
  · intro μ ν x hx
    have hp := (le_div_iff₀ (by positivity : 0 < (L ^ i) ^ 2)).1 (hP μ ν x hx)
    apply (le_div_iff₀ (by positivity : 0 < (L ^ n) ^ 2)).2
    let value := hs ((↑(plaq U μ ν x) : Mat) - 1)
    calc
      value * (L ^ n) ^ 2 ≤ value * (gain * L ^ i) ^ 2 := by
        gcongr
        exact hs_nonneg _
      _ = gain ^ 2 * (value * (L ^ i) ^ 2) := by ring
      _ ≤ gain ^ 2 * (30 * L ^ 3 * M * α₀) := mul_le_mul_of_nonneg_left hp (sq_nonneg _)
      _ ≤ gain ^ 2 * (Real.sqrt N * (30 * L ^ 3 * M * α₀)) := by
        exact mul_le_mul_of_nonneg_left
          (le_mul_of_one_le_left (by positivity) (one_le_sqrt_rank (N := N))) (sq_nonneg _)
      _ = _ := by ring
  · intro μ x hx hxμ
    refine ⟨hA μ x, ?_⟩
    calc
      _ ≤ (gain * L ^ i) * ‖A μ x‖ := mul_le_mul_of_nonneg_right hscale (norm_nonneg _)
      _ = gain * (L ^ i * ‖A μ x‖) := by ring
      _ ≤ gain * α₁ := mul_le_mul_of_nonneg_left
        (hCov.value i μ x (Set.mem_univ x) (hB x hx) (hB _ hxμ)) hgain

private theorem retainedWalk_layer_data [NeZero N]
    {ΩD : Set (Tor (ellT S.L S.mT))} {G : GaugeGroup N} {U : Config N (SequenceAverages.N0 S)}
    (hU : IsGField G U) {A : Form1 N (SequenceAverages.N0 S)} (hA : ∀ μ x, A μ x ∈ G.lieC)
    {α₀ α₁ limit : ℝ} (hα₀ : 0 ≤ α₀) (h320 : 320 * L * M * α₀ ≤ 1)
    (hCov : RegCovFieldOn S Set.univ U A α₁)
    (hwide : WideDom S (S.ef ⁻¹' ΩD))
    (hRM : 21 * L * M ≤ ((S.R * S.L ^ S.mM : ℕ) : ℝ))
    (hReg : S.toDomSeq.RegWide G S.mM U α₀ (dirichletRegularSites S ΩD))
    (hSiteLimit : 30 * Real.sqrt N * L ^ 3 * M * α₀ + α₁ ≤ limit)
    (hBondLimit : 30 * Real.sqrt N * L ^ 5 * M * α₀ + L * α₁ ≤ limit)
    {Q : Set Fine} {layer : ℕ → Set (Tor (ellT S.L S.mT))}
    {layerBond : ℕ → Tor (ellT S.L S.mT) → Fin 4 → Prop}
    (hsite : ∀ n y, y ∈ layer n → S.Δy (n, y) ⊆ S.Ω n)
    (hbond : ∀ n y μ, layerBond n y μ → S.blocks n y μ ⊆ S.Ω (n - 1))
    (hbondOne : ∀ y μ, layerBond 1 y μ → S.blocks 1 y μ ⊆ ΩD) :
    RetainedWalkLayerData G U A α₀ α₁ limit Q layer layerBond := by
  have hLp : 0 < L := by exact_mod_cast S.Lpos
  have hL : 1 ≤ L := by exact_mod_cast (show 1 ≤ S.L from S.three_le_L.trans' (by decide))
  have hnear {i : ℕ} (hi : 1 ≤ i) {x : Fine} (hx : S.ef x ∈ S.Ω i) :
      x ∈ nearD S (S.ef ⁻¹' ΩD) :=
    mem_nearD_of_mem (hwide.hwide x (S.Ω_anti hi hx)).1
  constructor
  · intro n y _ hy
    have hB (x : Fine) (hx : x ∈ S.ef ⁻¹' S.Δy (n, S.ef y)) : S.ef x ∈ S.Ω n := hsite n _ hy hx
    have hp : PlaqBoundHS U (S.ef ⁻¹' S.Δy (n, S.ef y)) (30 * L ^ 3 * M * α₀ / (L ^ n) ^ 2) := by
      by_cases hn : n = 0
      · subst n
        exact plaqBound_of_two_sites U (by positivity) y y
          (fun x hx => Or.inl (eq_of_mem_zero_block y hx))
      · exact retainedWalk_plaquette_bound hα₀ h320 hwide hRM hReg hB
          (fun _ hx => hnear (by omega) (hB _ hx))
    have hscale : L ^ n ≤ 1 * L ^ n := by rw [one_mul]
    have hlimit : 30 * Real.sqrt N * L ^ 3 * M * α₀ * 1 ^ 2 + 1 * α₁ ≤ limit := by
      simpa using hSiteLimit
    simpa using retainedWalk_average_at_scale hU hA hα₀ hCov hB hp hscale hlimit
  · intro n y μ _ _ hc
    have hB (x : Fine) (hx : x ∈ S.ef ⁻¹' S.blocks n (S.ef y) μ) : S.ef x ∈ S.Ω (n - 1) :=
      hbond n _ μ hc hx
    have hp : PlaqBoundHS U (S.ef ⁻¹' S.blocks n (S.ef y) μ)
        (30 * L ^ 3 * M * α₀ / (L ^ (n - 1)) ^ 2) := by
      by_cases hn : n = 0
      · subst n
        apply plaqBound_of_two_sites U (by positivity) y (y + unit _ μ)
        intro x hx
        rcases (show S.ef x ∈ S.Δy (0, S.ef y) ∨ S.ef x ∈ S.Δy (0, S.bend 0 (S.ef y) μ) from hx) with hx | hx
        · exact Or.inl (eq_of_mem_zero_block y hx)
        · rw [← ef_add_unit] at hx
          exact Or.inr (eq_of_mem_zero_block (y + unit _ μ) hx)
      · apply retainedWalk_plaquette_bound hα₀ h320 hwide hRM hReg hB
        intro x hx
        by_cases hn₁ : n = 1
        · subst n
          exact mem_nearD_of_mem (S := S) (ΩD := S.ef ⁻¹' ΩD) (hbondOne _ μ hc hx)
        · exact hnear (by omega) (hB x hx)
    have hscale : L ^ n ≤ L * L ^ (n - 1) := by
      by_cases hn : n = 0
      · simpa [hn] using hL
      · rw [← pow_succ', Nat.sub_add_cancel (by omega : 1 ≤ n)]
    have he : 30 * Real.sqrt N * L ^ 3 * M * α₀ * L ^ 2 =
        30 * Real.sqrt N * L ^ 5 * M * α₀ := by ring
    have hlimit : 30 * Real.sqrt N * L ^ 3 * M * α₀ * L ^ 2 + L * α₁ ≤ limit := by
      rwa [he]
    simpa only [he] using retainedWalk_average_at_scale hU hA hα₀ hCov hB hp hscale hlimit

private theorem retainedWalk_site_geometry (T : SeqDom) {n : ℕ} {y : Tor (ellT T.L T.mT)}
    (hy : y ∈ T.Γ n) : T.Δy (n, y) ⊆ T.Ω n := by
  have hn : n ≤ T.k := by
    by_contra! hn
    exact (T.Ω_top _ hn ▸ hy.1.1).elim
  exact fun _ hx => T.Δ_subset_Ω hn hy.1.2 hy.1.1 ((T.mem_Δy.mp hx).1)
private theorem retained_walk_small_of_global_cov [NeZero N]
    (hM : 12 ≤ S.L ^ S.mM) (hR : 12 * S.L ≤ S.R)
    (hT : 10 * S.L ^ S.mM < S.L ^ S.mT)
    (hRM : 21 * L * M ≤ ((S.R * S.L ^ S.mM : ℕ) : ℝ))
    {e m' : ℕ} (he : 2 ≤ e) (hme : m' + 1 ≤ e) (heM : e + 1 ≤ S.mM)
    {ΩD : Set (Tor (ellT S.L S.mT))} (hD : GridDirichlet S hM hR ΩD)
    (hWide : S.IsWide ΩD)
    (G : GaugeGroup N) (U₀ : Config N (SequenceAverages.N0 S)) (hU₀ : IsGField G U₀)
    (A : Form1 N (SequenceAverages.N0 S)) {α₀ α₁ cSF cAverage : ℝ}
    (hα₀ : 0 ≤ α₀) (hα₁ : 0 ≤ α₁) (hcSF : cSF ≤ 1 / (32 * L))
    (hReg : S.toDomSeq.RegWide G S.mM U₀ α₀ (dirichletRegularSites S ΩD))
    (hLie : ∀ μ x, A μ x ∈ G.lieC)
    (hCov : RegCovFieldOn S Set.univ U₀ A α₁)
    (hsmall : M * α₀ + α₁ ≤ retainedWalkThreshold L cSF cAverage N) :
    RetainedWalkSmallConclusion hM hR hme heM hD G U₀ A α₀ α₁ cSF cAverage := by
  have hwide := retainedFluctuation_wideDom_of_isWide hWide
  obtain ⟨hSF, h320, hSiteLimit, hBondLimit⟩ := retainedWalk_budgets hα₀ hα₁ hcSF hsmall
  have hLocal := @retainedWalk_layer_data S N _ ΩD G U₀ hU₀ A hLie α₀ α₁ cAverage
    hα₀ h320 hCov hwide hRM hReg hSiteLimit hBondLimit
  have hsep : 2 * S.L ≤ S.R * S.L ^ S.mM := by
    have hm := Nat.one_le_pow S.mM S.L S.Lpos
    exact (show 2 * S.L ≤ S.R by omega).trans (Nat.le_mul_of_pos_right _ (by omega))
  have hmargin := retainedFluctuation_margin_of_isWide hWide
  have hdist : 3 / 2 * sp S.L S.k 1 ≤ 2 * sp S.L S.k 1 :=
    mul_le_mul_of_nonneg_right (by norm_num) (sp_pos S.Lpos 1).le
  refine ⟨hSF, fun q hq => ?_⟩
  obtain ⟨hRegion, hCube⟩ := retainedWalk_cube hM hR hT hRM hD hwide hα₀ hα₁ hReg hLie hCov hq
  refine ⟨hRegion, hCube, ?_, ?_⟩
  · apply hLocal (fun _ _ => retainedWalk_site_geometry S)
      (fun _ _ _ hc _ hx => S.layer_bonds_ii hsep hc hx)
    intro y μ hc x hx
    obtain ⟨z, hz, hzx⟩ := S.near_end hc hx
    exact hmargin z hz x (hzx.trans hdist)
  · intro q' hq' r hr
    let hq₀ := inD_of_inDdir S hM hR hD hq'
    let T := (cubeLoc hM hR hme heM (r := r) hq₀).toSeqDom
    have hsub (n : ℕ) : T.Ω n ⊆ S.Ω n := Ωl_subset hM hR hme heM hq₀ hr n
    have hsepT : 2 * T.L ≤ T.R * T.L ^ T.mM := by
      change 2 * S.L ≤ S.L ^ (e - m') * S.L ^ m'
      rw [← pow_add, Nat.sub_add_cancel (by omega : m' ≤ e)]
      calc
        2 * S.L ≤ S.L ^ 1 * S.L := by
          simpa using Nat.mul_le_mul_right S.L ((by decide : 2 ≤ 3).trans S.three_le_L)
        _ = S.L ^ 2 := by ring
        _ ≤ S.L ^ e := Nat.pow_le_pow_right S.Lpos he
    apply hLocal (fun n y hy => (retainedWalk_site_geometry T hy).trans (hsub n))
      (fun n _ _ hc _ hx => hsub (n - 1) (T.layer_bonds_ii hsepT hc hx))
    intro y μ hc x hx
    obtain ⟨z, hz, hzx⟩ := T.near_end hc hx
    exact hmargin z (hsub 1 hz) x (hzx.trans hdist)

/-- `lem:walk-small` for a wide Dirichlet domain, including the torus.
The averaging bounds use the background field and the same endpoint-based
continuation used on the retained walk cubes. -/
theorem retained_walk_small [NeZero N]
    (hM : 12 ≤ S.L ^ S.mM) (hR : 12 * S.L ≤ S.R)
    (hT : 10 * S.L ^ S.mM < S.L ^ S.mT)
    (hRM : 21 * L * M ≤ ((S.R * S.L ^ S.mM : ℕ) : ℝ))
    {e m' : ℕ} (he : 2 ≤ e) (hme : m' + 1 ≤ e) (heM : e + 1 ≤ S.mM)
    {ΩD : Set (Tor (ellT S.L S.mT))} (hD : GridDirichlet S hM hR ΩD)
    (hWide : S.IsWide ΩD)
    (G : GaugeGroup N) (U₀ : Config N (SequenceAverages.N0 S)) (hU₀ : IsGField G U₀)
    (A : Form1 N (SequenceAverages.N0 S)) {α₀ α₁ cSF cAverage : ℝ}
    (hα₀ : 0 ≤ α₀) (hα₁ : 0 ≤ α₁) (hcSF : cSF ≤ 1 / (32 * L))
    (hReg : S.toDomSeq.RegWide G S.mM U₀ α₀ (dirichletRegularSites S ΩD))
    (hLie : ∀ μ x, x ∈ nearD S (S.ef ⁻¹' ΩD) → A μ x ∈ G.lieC)
    (hCov : RegCovFieldOn S (nearD S (S.ef ⁻¹' ΩD)) U₀ A α₁)
    (hsmall : M * α₀ + α₁ ≤ retainedWalkThreshold L cSF cAverage N) :
    RetainedWalkSmallConclusion hM hR hme heM hD G U₀
      (retainedWalkForm (S := S) (S.ef ⁻¹' ΩD) A) α₀ α₁ cSF cAverage :=
  retained_walk_small_of_global_cov hM hR hT hRM he hme heM hD hWide G U₀ hU₀ _ hα₀ hα₁ hcSF hReg
    (retainedWalkForm_lieC G hLie)
    (retainedWalkForm_regular G hU₀ hα₁ (retainedFluctuation_wideDom_of_isWide hWide) hCov) hsmall

/-- The same walk estimates for the collar extension used by the locality
theorems for the wide-domain Dirichlet operators. -/
theorem retained_walk_small_truncD [NeZero N]
    (hM : 12 ≤ S.L ^ S.mM) (hR : 12 * S.L ≤ S.R)
    (hT : 10 * S.L ^ S.mM < S.L ^ S.mT)
    (hRM : 21 * L * M ≤ ((S.R * S.L ^ S.mM : ℕ) : ℝ))
    {e m' : ℕ} (he : 2 ≤ e) (hme : m' + 1 ≤ e) (heM : e + 1 ≤ S.mM)
    {ΩD : Set (Tor (ellT S.L S.mT))} (hD : GridDirichlet S hM hR ΩD)
    (hWide : S.IsWide ΩD)
    (G : GaugeGroup N) (U₀ : Config N (SequenceAverages.N0 S)) (hU₀ : IsGField G U₀)
    (A : Form1 N (SequenceAverages.N0 S)) {α₀ α₁ cSF cAverage : ℝ}
    (hα₀ : 0 ≤ α₀) (hα₁ : 0 ≤ α₁) (hcSF : cSF ≤ 1 / (32 * L))
    (hReg : S.toDomSeq.RegWide G S.mM U₀ α₀ (dirichletRegularSites S ΩD))
    (hLie : ∀ μ x, x ∈ nearD S (S.ef ⁻¹' ΩD) → A μ x ∈ G.lieC)
    (hCov : RegCovFieldOn S (nearD S (S.ef ⁻¹' ΩD)) U₀ A α₁)
    (hsmall : M * α₀ + α₁ ≤ retainedWalkThreshold L cSF cAverage N) :
    RetainedWalkSmallConclusion hM hR hme heM hD G U₀
      (truncD S (S.ef ⁻¹' ΩD) A) α₀ α₁ cSF cAverage := by
  refine retained_walk_small_of_global_cov hM hR hT hRM he hme heM hD hWide G U₀ hU₀ _ hα₀ hα₁ hcSF hReg
    (fun μ x => ?_)
    (regCovField_truncD G hU₀ hα₁ (retainedFluctuation_wideDom_of_isWide hWide) hCov) hsmall
  by_cases hx : x ∈ nearD S (S.ef ⁻¹' ΩD)
  · simpa only [truncD_of_mem hx] using hLie μ x hx
  · rw [truncD_of_not_mem hx]
    exact GaugeGroup.lie_subset_lieC G.zero_mem_lie

/-- Collar continuation satisfies the walk estimates and preserves all seven
Dirichlet operators at the walk parameter `𝖺 = 1`. -/
theorem retained_walk_small_truncD_with_operators [NeZero N]
    (hM : 12 ≤ S.L ^ S.mM) (hR : 12 * S.L ≤ S.R)
    (hT : 10 * S.L ^ S.mM < S.L ^ S.mT)
    (hRM : 21 * L * M ≤ ((S.R * S.L ^ S.mM : ℕ) : ℝ))
    {e m' : ℕ} (he : 2 ≤ e) (hme : m' + 1 ≤ e) (heM : e + 1 ≤ S.mM)
    {ΩD : Set (Tor (ellT S.L S.mT))} (hD : GridDirichlet S hM hR ΩD)
    (hWide : S.IsWide ΩD)
    (G : GaugeGroup N) (hG : G.LieInput)
    (U₀ : Config N (SequenceAverages.N0 S)) (hU₀ : IsGField G U₀)
    (A : Form1 N (SequenceAverages.N0 S)) {α₀ α₁ cSF cAverage : ℝ}
    (hα₀ : 0 ≤ α₀) (hα₁ : 0 ≤ α₁) (hcSF : cSF ≤ 1 / (32 * L))
    (hReg : S.toDomSeq.RegWide G S.mM U₀ α₀ (dirichletRegularSites S ΩD))
    (hLie : ∀ μ x, x ∈ nearD S (S.ef ⁻¹' ΩD) → A μ x ∈ G.lieC)
    (hCov : RegCovFieldOn S (nearD S (S.ef ⁻¹' ΩD)) U₀ A α₁)
    (hsmall : M * α₀ + α₁ ≤ retainedWalkThreshold L cSF cAverage N) :
    let D := S.ef ⁻¹' ΩD
    let A' := truncD S D A
    let U : Config N (SequenceAverages.N0 S) := fun μ x => expU (Complex.I • A μ x) * U₀ μ x
    let V : Config N (SequenceAverages.N0 S) := fun μ x => expU (Complex.I • A' μ x) * U₀ μ x
    RetainedWalkSmallConclusion hM hR hme heM hD G U₀ A' α₀ α₁ cSF cAverage ∧
      CubeSmallFieldOperatorAgreement hG D U V := by
  refine ⟨retained_walk_small_truncD hM hR hT hRM he hme heM hD hWide G U₀ hU₀ A hα₀
    hα₁ hcSF hReg hLie hCov hsmall, ?_⟩
  have hL : (1 : ℝ) ≤ L := by exact_mod_cast (show 1 ≤ S.L from S.three_le_L.trans' (by decide))
  have hmass : 1 ≤ M := one_le_pow₀ hL
  have hsep : 2 * L ≤ ((S.R * S.L ^ S.mM : ℕ) : ℝ) := by
    linarith only [hL, hRM, mul_le_mul_of_nonneg_left hmass (by positivity : 0 ≤ 21 * L)]
  exact cube_small_field_operators_agree hG _ _ _ hsep (hn_of_mM S (by omega))
    (retainedFluctuation_wideDom_of_isWide hWide) (fun μ x hx => by rw [truncD_of_mem hx])

/-- Every clipped local domain inherits the ambient collar agreement. -/
theorem retained_walk_small_truncD_local_operators [NeZero N]
    {G : GaugeGroup N} (hG : G.LieInput)
    (hM : 12 ≤ S.L ^ S.mM) (hR : 12 * S.L ≤ S.R)
    {e m' r : ℕ} (hm' : 2 ≤ m') (hme : m' + 1 ≤ e) (heM : e + 1 ≤ S.mM)
    (hr : r ≤ 4) (hSep : 21 * S.L ≤ S.L ^ (e - m'))
    {q : (toScales S hM hR).Idx} (hq : (toDomains S hM hR).InD q)
    {ΩD : Set (Tor (ellT S.L S.mT))} (hWide : S.IsWide ΩD)
    (U₀ : Config N (SequenceAverages.N0 S)) (A : Form1 N (SequenceAverages.N0 S)) :
    let T := (cubeLoc hM hR hme heM (r := r) hq).toSeqDom
    let Ω := cubeSmallFieldDomain hM hR hme heM (r := r) hq ΩD
    let U : Config N (SequenceAverages.N0 S) := fun μ x => expU (Complex.I • A μ x) * U₀ μ x
    let V : Config N (SequenceAverages.N0 S) :=
      fun μ x => expU (Complex.I • truncD S (S.ef ⁻¹' ΩD) A μ x) * U₀ μ x
    CubeSmallFieldOperatorAgreement (S := T) hG (T.ef ⁻¹' Ω) U V := by
  dsimp only
  let T := (cubeLoc hM hR hme heM (r := r) hq).toSeqDom
  let Ω := cubeSmallFieldDomain hM hR hme heM (r := r) hq ΩD
  have hWide' : T.IsWide Ω :=
    cube_small_field_clipped_isWide hM hR hme heM hq (by omega) hr hWide
  have hSep' : 21 * T.L ≤ T.R := hSep
  have hSep₂ : 2 * T.L ≤ T.R := by omega
  have hRM : 2 * (T.L : ℝ) ≤ ((T.R * T.L ^ T.mM : ℕ) : ℝ) := by
    exact_mod_cast hSep₂.trans (Nat.le_mul_of_pos_right _ (pow_pos T.Lpos _))
  apply cube_small_field_operators_agree (S := T) hG _ _ _ hRM (hn_of_mM T hm')
    (retainedFluctuation_wideDom_of_isWide hWide')
  intro i x hx
  obtain ⟨z, hz, hxz⟩ := hx
  have hx' : x ∈ nearD S (S.ef ⁻¹' ΩD) := ⟨z, hz.1, hxz⟩
  rw [truncD_of_mem hx']

end

end CoreLean.WalkLocal
