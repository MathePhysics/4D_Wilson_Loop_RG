module

public import CoreLean.WalkLemmaStatements
public import CoreLean.WalkOneCube
public import CoreLean.WalkLocalDomainsOpen

@[expose] public section

/-! # `lem:local-units`

BALABAN_CORE.tex, l. 10025–10057.

* The expansions (`lem:local-units`(ii), last clause): at every admissible quadruple, `Σ_□T h_□² = T` on the inputs
  supported in `Ω_D`, since `Σ_{□ ∈ 𝒟}h_□² = 1` on `Ω_D` (`hWDir_sum`) and `h_□ = 0` for the cubes not in `𝒟`
  (`expansionOn_of_partition`, with the partitions `partition_site`, `partition_form`, `partition_data`). -/

open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean
namespace WalkFamilies

open Lattices SeqDom SequenceAverages WalkBridge WalkLocal PartitionUnity SequenceOperators
open Classical

variable {N : ℕ} {S : SeqDom} {hM : 12 ≤ S.L ^ S.mM} {hR : 12 * S.L ≤ S.R}
variable {ΩD : Set (Tor (ellT S.L S.mT))}

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "GLN" => (Matrix (Fin N) (Fin N) ℂ)ˣ

/-! ### The expansions -/

/-- `h_□ = 0` for a cube which is not a cube of the Dirichlet domain. -/
lemma hWDir_eq_zero (hD : GridDirichlet S hM hR ΩD) {q : Cube S hM hR}
    (hq : ¬ (toDomainsDirichlet S hM hR hD).InD q) (x : Site (SequenceAverages.N0 S)) : hWDir S hM hR hD q x = 0 := by
  simp [hWDir, Domains.hpu, hq]

/-- **`Σ_{□ ∈ 𝒟}h_□² = 1` on `Ω_D`**, the sum over the cubes of the Dirichlet domain. -/
lemma hWDir_sum_D (hD : GridDirichlet S hM hR ΩD) {x : Site (SequenceAverages.N0 S)} (hx : S.ef x ∈ ΩD) :
    ∑ q : {q : Cube S hM hR // (toDomainsDirichlet S hM hR hD).InD q}, hWDir S hM hR hD q.1 x ^ 2 = 1 := by
  classical
  rw [← hWDir_sum S hM hR hD hx]
  rw [← Finset.sum_subtype (Finset.univ.filter fun q => (toDomainsDirichlet S hM hR hD).InD q)
    (fun q => by simp) (fun q => hWDir S hM hR hD q x ^ 2)]
  refine Finset.sum_filter_of_ne fun q _ hq => ?_
  by_contra h
  exact hq (by rw [hWDir_eq_zero hD h x]; ring)

/-- **The partition of the sources and fields (`0`-forms)** supported in `Ω_D`. -/
lemma partition_site (hD : GridDirichlet S hM hR ΩD) (f : Site (SequenceAverages.N0 S) → Mat)
    (hf : ∀ x, S.ef x ∉ ΩD → f x = 0) :
    ∑ q : {q : Cube S hM hR // (toDomainsDirichlet S hM hR hD).InD q},
      hmulL (fun x => hWDir S hM hR hD q.1 x ^ 2) f = f := by
  funext x
  rw [Finset.sum_apply]
  show ∑ q : {q : Cube S hM hR // (toDomainsDirichlet S hM hR hD).InD q},
    (((hWDir S hM hR hD q.1 x ^ 2 : ℝ) : ℂ)) • f x = f x
  by_cases hx : S.ef x ∈ ΩD
  · rw [← Finset.sum_smul, ← Complex.ofReal_sum, hWDir_sum_D hD hx, Complex.ofReal_one, one_smul]
  · simp [hf x hx]

/-- **The partition of the `1`-forms** supported in `Ω_D` (by the first end). -/
lemma partition_form (hD : GridDirichlet S hM hR ΩD) (f : Form1 N (SequenceAverages.N0 S))
    (hf : ∀ μ x, S.ef x ∉ ΩD → f μ x = 0) :
    ∑ q : {q : Cube S hM hR // (toDomainsDirichlet S hM hR hD).InD q},
      HL (fun x => hWDir S hM hR hD q.1 x ^ 2) f = f := by
  funext μ
  rw [Finset.sum_apply]
  exact partition_site hD (f μ) (fun x hx => hf μ x hx)

/-- **The partition of the data on the layers** supported at the bonds whose first end lies in `Ω_D`, with
`h̄_□(c) = h_□(c₋)`. -/
lemma partition_data (hD : GridDirichlet S hM hR ΩD) (ν : SequenceIndex.LBond S → Mat)
    (hν : ∀ c, S.ef (BlockFormDirichlet.LayerBump.initialFine S c) ∉ ΩD → ν c = 0) :
    ∑ q : {q : Cube S hM hR // (toDomainsDirichlet S hM hR hD).InD q},
      ConcretePairing.mulW (fun c : SequenceIndex.LBond S =>
        (((hWDir S hM hR hD q.1 (BlockFormDirichlet.LayerBump.initialFine S c)) ^ 2 : ℝ) : ℂ)) ν = ν := by
  funext c
  rw [Finset.sum_apply]
  show ∑ q : {q : Cube S hM hR // (toDomainsDirichlet S hM hR hD).InD q},
    (((hWDir S hM hR hD q.1 (BlockFormDirichlet.LayerBump.initialFine S c)) ^ 2 : ℝ) : ℂ) • ν c = ν c
  by_cases hx : S.ef (BlockFormDirichlet.LayerBump.initialFine S c) ∈ ΩD
  · rw [← Finset.sum_smul, ← Complex.ofReal_sum, hWDir_sum_D hD hx, Complex.ofReal_one, one_smul]
  · simp [hν c hx]

/-- **An expansion from a partition**: if the multipliers `m_ι` sum to the identity on the inputs supported in `X`,
then `T m_ι` is an expansion of `T` there. -/
lemma expansionOn_of_partition {E₁ E₂ : Type*} [NormedAddCommGroup E₁] [NormedSpace ℂ E₁] [NormedAddCommGroup E₂]
    [NormedSpace ℂ E₂] (κ₁ : ObjKind (N := N) (S := S) E₁) (X : Set (Site (SequenceAverages.N0 S))) {I : Type*}
    [Fintype I] (m : I → E₁ →L[ℂ] E₁) (T : Quad S N → E₁ →L[ℂ] E₂) (Φ : Quad S N)
    (hm : ∀ f, κ₁.rest X f = f → ∑ ι, m ι f = f) :
    IsWalkExpansionOn κ₁ X (fun ι Φ => (T Φ).comp (m ι)) Φ (T Φ) := by
  intro f hf
  have h := hasSum_fintype (fun ι => ((T Φ).comp (m ι)) f)
  simp only [ContinuousLinearMap.comp_apply, ← map_sum, hm f hf] at h
  exact h

/-! ### The geometry of a cube of `𝒟` -/

/-- **The points near a cube of `𝒟_j` are not in `Ω_{j+2}`**: within `s_j` of the centre of the cube (the separation of
`Ω_{j+2}` from the complement of `Ω_{j+1}`, which the cube meets; the argument of `hpu_scale`). -/
theorem notMem_Ω2_of_near {Sc : Scales} (D : Domains Sc) {q : Sc.Idx} (hI : D.InD q) {z : Fin 4 → ℝ}
    (hz : dT Sc.hℓ z (cen (Sc.s q.1) q.2) < Sc.s q.1) : z ∉ D.Ω ((q.1 : ℕ) + 2) := by
  obtain ⟨ε, hsub, hnot, -⟩ := hI
  obtain ⟨p, hp, hpn⟩ := Set.not_subset.1 hnot
  have hpc := dT_cen_of_mem Sc hp
  have hs := Sc.s_pos q.1
  have hd : dT Sc.hℓ z p < 2 * Sc.s q.1 := by
    have := dT_triangle Sc.hℓ z (cen (Sc.s q.1) q.2) p
    rw [dT_comm Sc.hℓ (cen (Sc.s q.1) q.2) p] at this
    linarith
  have hR := Sc.hR
  have hL := Sc.L_ge
  have hq := Nat.lt_succ_iff.1 q.1.2
  intro hz2
  rcases Nat.lt_or_ge ((q.1 : ℕ) + 1) Sc.k with h0 | h0
  · have hsep := D.hsep ((q.1 : ℕ) + 1) (by omega) h0 p hpn z hz2
    rw [dT_comm] at hsep
    have h3 : Sc.s q.1 ≤ Sc.s ((q.1 : ℕ) + 1) := Sc.s_mono (by omega)
    have : (2 : ℝ) ≤ Sc.R := by nlinarith
    nlinarith
  · have : D.Ω ((q.1 : ℕ) + 2) ⊆ D.Ω (Sc.k + 1) := D.anti_le (by omega)
    rw [D.hΩk] at this
    exact this hz2

/-- **The scale near a cube of `𝒟_j`**: a site within `M_wa_j` of the centre has the scale at most `j + 1`. -/
lemma sc_le_of_near (hD : GridDirichlet S hM hR ΩD) {q : Cube S hM hR}
    (hq : (toDomainsDirichlet S hM hR hD).InD q) {x : Site (SequenceAverages.N0 S)}
    (hx : dist (S.ef x) (cubeC hM hR (q := q)) < sM S q.1) : S.toDomSeq.sc x ≤ (q.1 : ℕ) + 1 := by
  by_contra hc
  have hmem : S.ef x ∈ S.Ω ((q.1 : ℕ) + 2) := (S.toDomSeq.mem_iff x _).2 (by omega)
  refine notMem_Ω2_of_near (toDomainsDirichlet S hM hR hD) hq (z := WalkBridge.lift S x) ?_ ?_
  · have e : dT (WalkBridge.toScales S hM hR).hℓ (WalkBridge.lift S x) (cen ((WalkBridge.toScales S hM hR).s q.1) q.2) =
        dist (S.ef x) (cubeC hM hR (q := q)) := by
      rw [dT_eq, dist_eq_norm]; rfl
    rw [e]; exact hx
  · show qT (ellT S.L S.mT) (WalkBridge.lift S x) ∈ S.Ω ((q.1 : ℕ) + 2)
    rwa [qT_lift]

/-! ### The block norms -/

/-- The supremum over a block of a function of the sites is attained among finitely many values. -/
lemma blk_finite (y : WalkLocal.Bp S) (F : Site (SequenceAverages.N0 S) → ℝ) :
    {t | ∃ x ∈ SmallFieldBlocks.Blk S.toDomSeq (S.toDomSeq.sc y.1) y.1, t = F x}.Finite := by
  refine ((SmallFieldBlocks.Blk S.toDomSeq (S.toDomSeq.sc y.1) y.1).finite_toSet.image F).subset ?_
  rintro t ⟨x, hx, rfl⟩
  exact ⟨x, hx, rfl⟩

/-- `‖g(x)‖ ≤ [g]_y` for a source and a site of the block of `y`. -/
lemma blk_source_le (U : Config N (SequenceAverages.N0 S)) (β : ℝ) {k : ℕ}
    (g : Fin k → Site (SequenceAverages.N0 S) → Mat) (y : WalkLocal.Bp S) {x : Site (SequenceAverages.N0 S)}
    (hx : x ∈ SmallFieldBlocks.Blk S.toDomSeq (S.toDomSeq.sc y.1) y.1) :
    ‖fun i => g i x‖ ≤ WalkLocal.retainedBlockNorm U β (.source k) g y :=
  le_csSup (blk_finite y fun x => ‖fun i => g i x‖).bddAbove ⟨x, hx, rfl⟩

/-- `[g]_y ≤ M` for a source bounded by `M ≥ 0` on the block of `y`. -/
lemma blk_source_le_of (U : Config N (SequenceAverages.N0 S)) (β : ℝ) {k : ℕ}
    (g : Fin k → Site (SequenceAverages.N0 S) → Mat) (y : WalkLocal.Bp S) {M : ℝ} (hM0 : 0 ≤ M)
    (h : ∀ x ∈ SmallFieldBlocks.Blk S.toDomSeq (S.toDomSeq.sc y.1) y.1, ‖fun i => g i x‖ ≤ M) :
    WalkLocal.retainedBlockNorm U β (.source k) g y ≤ M :=
  Real.sSup_le (fun t ⟨x, hx, ht⟩ => ht ▸ h x hx) hM0

/-- **The value and the difference of a field are bounded by its field norm** on the block:
`(a₀a_y)⁻¹‖u(x)‖ + ‖Du(x)‖ ≤ N_y(u)`. -/
lemma blk_field_le (U : Config N (SequenceAverages.N0 S)) (β : ℝ) {k : ℕ}
    (u : Fin k → Site (SequenceAverages.N0 S) → Mat) (y : WalkLocal.Bp S) {x : Site (SequenceAverages.N0 S)}
    (hx : x ∈ SmallFieldBlocks.Blk S.toDomSeq (S.toDomSeq.sc y.1) y.1) :
    (SequenceAverages.a0 S * WalkLocal.aB S y)⁻¹ * ‖fun i => u i x‖ +
        ‖fun j : Fin k × Fin 4 => Dfw ((SequenceAverages.a0 S : ℝ) : ℂ) U j.2 (u j.1) x‖ ≤
      WalkLocal.retainedBlockNorm U β (.field k) u y := by
  dsimp only [WalkLocal.retainedBlockNorm]
  refine (le_csSup (blk_finite y fun x => (SequenceAverages.a0 S * WalkLocal.aB S y)⁻¹ * ‖fun i => u i x‖ +
    ‖fun j : Fin k × Fin 4 => Dfw ((SequenceAverages.a0 S : ℝ) : ℂ) U j.2 (u j.1) x‖).bddAbove
      ⟨x, hx, rfl⟩).trans (le_add_of_nonneg_right ?_)
  refine Real.sSup_nonneg fun t ht => ?_
  obtain ⟨j, x, x', γ, -, -, -, -, rfl⟩ := ht
  exact mul_nonneg (Real.rpow_nonneg (div_nonneg (Nat.cast_nonneg _) (by unfold WalkLocal.aB; positivity)) _)
    (norm_nonneg _)

/-! ### The local factor `D_𝐔h²_□` -/

/-- Neighbouring sites are at the distance at most `a₀`. -/
lemma dist_ef_add_unit (x : Site (SequenceAverages.N0 S)) (μ : Fin 4) :
    dist (S.ef (x + unit _ μ)) (S.ef x) ≤ SequenceAverages.a0 S := by
  rw [dist_eq_norm]
  show ‖emb S.L S.k S.mT (x + unit _ μ) - emb S.L S.k S.mT x‖ ≤ eta S.L S.k
  rw [norm_emb_sub S.Lpos (N0_eq S)]
  have h1 : (Blocks.dinf (x + unit _ μ) x : ℝ) ≤ 1 := by exact_mod_cast dinf_add_unit x μ
  have := eta_pos (k := S.k) S.Lpos
  nlinarith

/-- `D_{𝐔,μ}(h f)(x) = h(x+μ)D_{𝐔,μ}f(x) + a⁻¹(h(x+μ) - h(x))f(x)`. -/
lemma Dfw_hmul {n : ℕ} [NeZero n] (a : ℂ) (U : Config N n) (μ : Fin 4) (h : Site n → ℝ) (f : Site n → Mat)
    (x : Site n) :
    Dfw a U μ (hmul h f) x = ((h (x + unit n μ) : ℝ) : ℂ) • Dfw a U μ f x +
      a⁻¹ • ((((h (x + unit n μ) - h x : ℝ)) : ℂ) • f x) := by
  simp only [Dfw, hmul, Ad_smul, Complex.ofReal_sub]
  module

/-- **The pointwise bound of `D_𝐔h²_□`**: on the block of `y`,
`‖D_{𝐔,μ}(h²f)(x)‖ ≤ (1 + 2K)N_y(f)`, `K = 776max(C,3)L + 3` (`h ≤ 1`, the Lipschitz bound of `h_□` over `s_j = M_wa_j`,
and, where `h_□ ≠ 0` at `x` or at `x + e_μ`, the scale of `y` at most `j + 1`). -/
lemma Dh2_le (hD : GridDirichlet S hM hR ΩD) {q : Cube S hM hR} (hq : (toDomainsDirichlet S hM hR hD).InD q)
    {C : ℝ} (hC0 : 0 ≤ C) (hC : ∀ x y, |prof x - prof y| ≤ C * |x - y|) (U : Config N (SequenceAverages.N0 S))
    (β : ℝ) (f : Site (SequenceAverages.N0 S) → Mat) (y : WalkLocal.Bp S) {x : Site (SequenceAverages.N0 S)}
    (hx : x ∈ SmallFieldBlocks.Blk S.toDomSeq (S.toDomSeq.sc y.1) y.1) (μ : Fin 4) :
    ‖Dfw (PairConcrete.aC S) U μ (hmul (fun z => hWDir S hM hR hD q z ^ 2) f) x‖ ≤
      (1 + 2 * (776 * max C 3 * S.L + 3)) * WalkLocal.retainedBlockNorm U β (.field 1) (fun _ => f) y := by
  set K : ℝ := 776 * max C 3 * S.L + 3 with hK
  have hK0 : 0 ≤ K := by positivity
  set Nf := WalkLocal.retainedBlockNorm U β (.field 1) (fun _ => f) y with hNf
  have ha0 := SequenceAverages.a0_pos S
  have haB : 0 < SequenceAverages.a0 S * WalkLocal.aB S y :=
    mul_pos ha0 (pow_pos (by exact_mod_cast S.Lpos) _)
  have hbf := blk_field_le U β (k := 1) (fun _ => f) y hx
  have hDf : ‖Dfw (PairConcrete.aC S) U μ f x‖ ≤ ‖fun j : Fin 1 × Fin 4 =>
      Dfw ((SequenceAverages.a0 S : ℝ) : ℂ) U j.2 ((fun _ => f) j.1) x‖ :=
    norm_le_pi_norm (fun j : Fin 1 × Fin 4 => Dfw ((SequenceAverages.a0 S : ℝ) : ℂ) U j.2 ((fun _ => f) j.1) x)
      ((0 : Fin 1), μ)
  have hnf : ‖fun _ : Fin 1 => f x‖ = ‖f x‖ := by
    refine le_antisymm ((pi_norm_le_iff_of_nonneg (norm_nonneg _)).2 fun _ => le_rfl) (norm_le_pi_norm (fun _ : Fin 1 => f x) 0)
  have hval : (SequenceAverages.a0 S * WalkLocal.aB S y)⁻¹ * ‖f x‖ ≤ Nf := by
    rw [← hnf]
    have := norm_nonneg (fun j : Fin 1 × Fin 4 => Dfw ((SequenceAverages.a0 S : ℝ) : ℂ) U j.2 ((fun _ => f) j.1) x)
    linarith
  have hN0 : 0 ≤ Nf := le_trans (mul_nonneg (inv_nonneg.2 haB.le) (norm_nonneg _)) hval
  have hDN : ‖Dfw (PairConcrete.aC S) U μ f x‖ ≤ Nf := by
    have := mul_nonneg (inv_nonneg.2 haB.le) (norm_nonneg (fun _ : Fin 1 => f x))
    linarith
  have hh : ∀ z, 0 ≤ hWDir S hM hR hD q z ∧ hWDir S hM hR hD q z ≤ 1 := fun z =>
    (toDomainsDirichlet S hM hR hD).pu_mem q (WalkBridge.lift S z)
  rw [Dfw_hmul]
  refine (norm_add_le _ _).trans ?_
  have t1 : ‖(((hWDir S hM hR hD q (x + unit _ μ) ^ 2 : ℝ) : ℂ)) • Dfw (PairConcrete.aC S) U μ f x‖ ≤ Nf := by
    rw [norm_smul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (by positivity)]
    have h1 : hWDir S hM hR hD q (x + unit _ μ) ^ 2 ≤ 1 := by
      have := hh (x + unit _ μ)
      exact pow_le_one₀ this.1 this.2
    calc hWDir S hM hR hD q (x + unit _ μ) ^ 2 * ‖Dfw (PairConcrete.aC S) U μ f x‖
        ≤ 1 * ‖Dfw (PairConcrete.aC S) U μ f x‖ := mul_le_mul_of_nonneg_right h1 (norm_nonneg _)
      _ ≤ Nf := by rw [one_mul]; exact hDN
  have t2 : ‖(PairConcrete.aC S)⁻¹ • ((((hWDir S hM hR hD q (x + unit _ μ) ^ 2 -
      hWDir S hM hR hD q x ^ 2 : ℝ)) : ℂ) • f x)‖ ≤ 2 * K * Nf := by
    rw [norm_smul, norm_smul, norm_inv, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs,
      Real.norm_eq_abs, abs_of_pos ha0]
    by_cases hz : hWDir S hM hR hD q x = 0 ∧ hWDir S hM hR hD q (x + unit _ μ) = 0
    · rw [hz.1, hz.2]; simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, sub_self, abs_zero,
        mul_zero, zero_mul]; positivity
    -- the scale of `y` is at most `j + 1`
    have hnear : dist (S.ef x) (cubeC hM hR (q := q)) ≤ 10 * sM S q.1 := by
      have hs := sM_pos (S := S) q.1
      have hsa : SequenceAverages.a0 S ≤ sM S q.1 := by
        have h1 : (1 : ℝ) ≤ ((S.L ^ S.mM : ℕ) : ℝ) := by exact_mod_cast Nat.one_le_pow _ _ S.Lpos
        have h2 : (1 : ℝ) ≤ (S.L : ℝ) ^ (q.1 : ℕ) := one_le_pow₀ (by exact_mod_cast S.Lpos)
        have hsp : sM S q.1 = ((S.L ^ S.mM : ℕ) : ℝ) * ((S.L : ℝ) ^ (q.1 : ℕ) * SequenceAverages.a0 S) := rfl
        rw [hsp]
        calc SequenceAverages.a0 S = 1 * (1 * SequenceAverages.a0 S) := by ring
          _ ≤ ((S.L ^ S.mM : ℕ) : ℝ) * ((S.L : ℝ) ^ (q.1 : ℕ) * SequenceAverages.a0 S) :=
            mul_le_mul h1 (mul_le_mul_of_nonneg_right h2 ha0.le) (by positivity) (by positivity)
      rcases not_and_or.1 hz with h0 | h0
      · have := dist_lt_of_hW_ne hM hR (q := q) (dir_cutoff_ne_zero hM hR hD h0)
        linarith
      · have h1 := dist_lt_of_hW_ne hM hR (q := q) (dir_cutoff_ne_zero hM hR hD h0)
        have h2 := dist_ef_add_unit x μ
        have h3 := dist_triangle (S.ef x) (S.ef (x + unit _ μ)) (cubeC hM hR (q := q))
        rw [dist_comm] at h2
        linarith
    have hscx := WalkLocal.sc_le_of_near hM hR (inD_of_inDdir S hM hR hD hq) hnear
    have hscy : S.toDomSeq.sc y.1 ≤ (q.1 : ℕ) + 1 := by
      rw [← SFBounds.sc_of_mem_blk S y.2 hx]; exact hscx
    -- the Lipschitz bound
    have hlip := hWDir_lip S hM hR hD hC0 hC q (x + unit _ μ) x
    have hd1 : (Blocks.dinf (x + unit _ μ) x : ℝ) ≤ 1 := by exact_mod_cast dinf_add_unit x μ
    have hsq : |hWDir S hM hR hD q (x + unit _ μ) ^ 2 - hWDir S hM hR hD q x ^ 2| ≤
        2 * |hWDir S hM hR hD q (x + unit _ μ) - hWDir S hM hR hD q x| := by
      have e : hWDir S hM hR hD q (x + unit _ μ) ^ 2 - hWDir S hM hR hD q x ^ 2 =
          (hWDir S hM hR hD q (x + unit _ μ) - hWDir S hM hR hD q x) *
            (hWDir S hM hR hD q (x + unit _ μ) + hWDir S hM hR hD q x) := by ring
      rw [e, abs_mul]
      have ha := hh (x + unit _ μ)
      have hb := hh x
      have : |hWDir S hM hR hD q (x + unit _ μ) + hWDir S hM hR hD q x| ≤ 2 := by
        rw [abs_le]; constructor <;> linarith [ha.1, ha.2, hb.1, hb.2]
      nlinarith [abs_nonneg (hWDir S hM hR hD q (x + unit _ μ) - hWDir S hM hR hD q x)]
    -- `‖f(x)‖ ≤ a₀a_yN_y(f)`
    have hfx : ‖f x‖ ≤ SequenceAverages.a0 S * WalkLocal.aB S y * Nf := by
      rw [inv_mul_le_iff₀ haB] at hval
      exact hval
    -- the ratio `a₀a_y/s_j ≤ L/M_w ≤ 1`
    have hs := sM_pos (S := S) q.1
    have hratio : SequenceAverages.a0 S * WalkLocal.aB S y ≤ (WalkBridge.toScales S hM hR).s q.1 := by
      show SequenceAverages.a0 S * (S.L : ℝ) ^ S.toDomSeq.sc y.1 ≤
        ((S.L ^ S.mM : ℕ) : ℝ) * sp S.L S.k q.1
      have hmM : S.mM ≠ 0 := by
        intro h0; rw [h0, pow_zero] at hM; omega
      have hML : (S.L : ℝ) ≤ ((S.L ^ S.mM : ℕ) : ℝ) := by exact_mod_cast Nat.le_self_pow hmM S.L
      have hp : (S.L : ℝ) ^ S.toDomSeq.sc y.1 ≤ (S.L : ℝ) ^ ((q.1 : ℕ) + 1) :=
        pow_le_pow_right₀ (by exact_mod_cast S.Lpos) hscy
      have hsp : sp S.L S.k q.1 = (S.L : ℝ) ^ (q.1 : ℕ) * SequenceAverages.a0 S := rfl
      rw [hsp, pow_succ] at *
      have hLj : (0 : ℝ) ≤ (S.L : ℝ) ^ (q.1 : ℕ) := by positivity
      nlinarith [mul_le_mul_of_nonneg_left hML (mul_nonneg hLj ha0.le)]
    have hspos : 0 < (WalkBridge.toScales S hM hR).s q.1 := hs
    -- assemble
    have hlip' : |hWDir S hM hR hD q (x + unit _ μ) - hWDir S hM hR hD q x| ≤
        K / (WalkBridge.toScales S hM hR).s q.1 * SequenceAverages.a0 S := by
      refine hlip.trans ?_
      have : (0 : ℝ) ≤ K / (WalkBridge.toScales S hM hR).s q.1 := by positivity
      calc K / (WalkBridge.toScales S hM hR).s q.1 * ((Blocks.dinf (x + unit _ μ) x : ℝ) * eta S.L S.k)
          ≤ K / (WalkBridge.toScales S hM hR).s q.1 * (1 * eta S.L S.k) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hd1 (eta_pos S.Lpos).le) this
        _ = _ := by rw [one_mul]
    calc (SequenceAverages.a0 S)⁻¹ * (|hWDir S hM hR hD q (x + unit _ μ) ^ 2 - hWDir S hM hR hD q x ^ 2| * ‖f x‖)
        ≤ (SequenceAverages.a0 S)⁻¹ * (2 * (K / (WalkBridge.toScales S hM hR).s q.1 * SequenceAverages.a0 S) *
            (SequenceAverages.a0 S * WalkLocal.aB S y * Nf)) := by
          gcongr
          exact hsq.trans (by linarith)
      _ = 2 * K * ((SequenceAverages.a0 S * WalkLocal.aB S y) / (WalkBridge.toScales S hM hR).s q.1) * Nf := by
          field_simp
      _ ≤ 2 * K * 1 * Nf := by
          gcongr
          rw [div_le_one hspos]; exact hratio
      _ = 2 * K * Nf := by ring
  calc _ ≤ Nf + 2 * K * Nf := add_le_add t1 t2
    _ = (1 + 2 * K) * Nf := by ring

/-- `a₀ ≤ s_j/12`. -/
lemma a0_le_sM (j : ℕ) (hM : 12 ≤ S.L ^ S.mM) : 12 * SequenceAverages.a0 S ≤ sM S j := by
  have ha0 := SequenceAverages.a0_pos S
  have h1 : (12 : ℝ) ≤ ((S.L ^ S.mM : ℕ) : ℝ) := by exact_mod_cast hM
  have h2 : (1 : ℝ) ≤ (S.L : ℝ) ^ j := one_le_pow₀ (by exact_mod_cast S.Lpos)
  have hsp : sM S j = ((S.L ^ S.mM : ℕ) : ℝ) * ((S.L : ℝ) ^ j * SequenceAverages.a0 S) := rfl
  rw [hsp]
  calc 12 * SequenceAverages.a0 S = 12 * (1 * SequenceAverages.a0 S) := by ring
    _ ≤ ((S.L ^ S.mM : ℕ) : ℝ) * ((S.L : ℝ) ^ j * SequenceAverages.a0 S) :=
      mul_le_mul h1 (mul_le_mul_of_nonneg_right h2 ha0.le) (by positivity) (by positivity)

/-- **`h_□` vanishes on the blocks of the points outside `□̃⁴`** and at the neighbours of their sites: such a site is at
the distance at least `s_j` from the centre (a block of the scale at most `j + 1` has the radius below `La_j ≤ s_j`;
one of the scale at least `j + 2` lies in `Ω_{j+2}`, at the distance at least `s_j`, `sc_le_of_near`). -/
lemma hWDir_zero_blk_far (hD : GridDirichlet S hM hR ΩD) {q : Cube S hM hR}
    (hq : (toDomainsDirichlet S hM hR hD).InD q) (y : WalkLocal.Bp S) (hy : y.1 ∉ enl q 4)
    {x : Site (SequenceAverages.N0 S)} (hx : x ∈ SmallFieldBlocks.Blk S.toDomSeq (S.toDomSeq.sc y.1) y.1)
    (μ : Fin 4) : hWDir S hM hR hD q x = 0 ∧ hWDir S hM hR hD q (x + unit _ μ) = 0 := by
  have hs := sM_pos (S := S) q.1
  have ha0 := SequenceAverages.a0_pos S
  have h12 := a0_le_sM (S := S) q.1 hM
  have hfar : sM S q.1 ≤ dist (S.ef x) (cubeC hM hR (q := q)) := by
    by_contra hlt
    push_neg at hlt
    have hscx := sc_le_of_near hD hq hlt
    have hscy : S.toDomSeq.sc y.1 ≤ (q.1 : ℕ) + 1 := by rw [← SFBounds.sc_of_mem_blk S y.2 hx]; exact hscx
    have hd := SFBounds.dinf_lt_of_blk S hx
    have hxy : dist (S.ef x) (S.ef y.1) < (S.L : ℝ) ^ S.toDomSeq.sc y.1 * SequenceAverages.a0 S := by
      rw [dist_eq_norm]
      show ‖emb S.L S.k S.mT x - emb S.L S.k S.mT y.1‖ < _
      rw [norm_emb_sub S.Lpos (N0_eq S)]
      exact mul_lt_mul_of_pos_right hd (eta_pos S.Lpos)
    have hmM : S.mM ≠ 0 := by
      intro h0; rw [h0, pow_zero] at hM; omega
    have hML : (S.L : ℝ) ≤ ((S.L ^ S.mM : ℕ) : ℝ) := by exact_mod_cast Nat.le_self_pow hmM S.L
    have hp : (S.L : ℝ) ^ S.toDomSeq.sc y.1 ≤ (S.L : ℝ) ^ ((q.1 : ℕ) + 1) :=
      pow_le_pow_right₀ (by exact_mod_cast S.Lpos) hscy
    have hsp : sM S q.1 = ((S.L ^ S.mM : ℕ) : ℝ) * ((S.L : ℝ) ^ (q.1 : ℕ) * SequenceAverages.a0 S) := rfl
    have hblk : (S.L : ℝ) ^ S.toDomSeq.sc y.1 * SequenceAverages.a0 S ≤ sM S q.1 := by
      rw [hsp]
      calc (S.L : ℝ) ^ S.toDomSeq.sc y.1 * SequenceAverages.a0 S ≤ (S.L : ℝ) ^ ((q.1 : ℕ) + 1) *
            SequenceAverages.a0 S := mul_le_mul_of_nonneg_right hp ha0.le
        _ = (S.L : ℝ) * ((S.L : ℝ) ^ (q.1 : ℕ) * SequenceAverages.a0 S) := by ring
        _ ≤ ((S.L ^ S.mM : ℕ) : ℝ) * ((S.L : ℝ) ^ (q.1 : ℕ) * SequenceAverages.a0 S) :=
          mul_le_mul_of_nonneg_right hML (by positivity)
    have hyf : (((4 : ℕ) : ℝ) + 1) * sM S q.1 < dist (S.ef y.1) (cubeC hM hR (q := q)) := by
      by_contra h; push_neg at h; exact hy h
    have htri := dist_triangle (S.ef y.1) (S.ef x) (cubeC hM hR (q := q))
    rw [dist_comm (S.ef y.1) (S.ef x)] at htri
    push_cast at hyf
    linarith
  refine ⟨?_, ?_⟩
  · by_contra h0
    have := dist_lt_of_hW_ne hM hR (q := q) (dir_cutoff_ne_zero hM hR hD h0)
    linarith
  · by_contra h0
    have h1 := dist_lt_of_hW_ne hM hR (q := q) (dir_cutoff_ne_zero hM hR hD h0)
    have h2 := dist_ef_add_unit x μ
    have h3 := dist_triangle (S.ef x) (S.ef (x + unit _ μ)) (cubeC hM hR (q := q))
    rw [dist_comm] at h2
    linarith

/-- The field norm is nonnegative. -/
lemma field_nonneg (U : Config N (SequenceAverages.N0 S)) (β : ℝ) {k : ℕ}
    (u : Fin k → Site (SequenceAverages.N0 S) → Mat) (y : WalkLocal.Bp S) :
    0 ≤ WalkLocal.retainedBlockNorm U β (.field k) u y := by
  dsimp only [WalkLocal.retainedBlockNorm]
  refine add_nonneg (Real.sSup_nonneg fun t ht => ?_) (Real.sSup_nonneg fun t ht => ?_)
  · obtain ⟨x, -, rfl⟩ := ht
    exact add_nonneg (mul_nonneg (inv_nonneg.2 (mul_pos (SequenceAverages.a0_pos S)
      (pow_pos (by exact_mod_cast S.Lpos) _)).le) (norm_nonneg _)) (norm_nonneg _)
  · obtain ⟨j, x, x', γ, -, -, -, -, rfl⟩ := ht
    exact mul_nonneg (Real.rpow_nonneg (div_nonneg (Nat.cast_nonneg _) (by unfold WalkLocal.aB; positivity)) _)
      (norm_nonneg _)

/-- The source norm is nonnegative. -/
lemma source_nonneg (U : Config N (SequenceAverages.N0 S)) (β : ℝ) {k : ℕ}
    (g : Fin k → Site (SequenceAverages.N0 S) → Mat) (y : WalkLocal.Bp S) :
    0 ≤ WalkLocal.retainedBlockNorm U β (.source k) g y :=
  Real.sSup_nonneg fun t ⟨_, _, ht⟩ => ht ▸ norm_nonneg _

/-- `h_□` vanishes outside `□̃⁴` (its support lies within `⅔s_j` of the centre). -/
lemma hWDir_zero_of_not_mem (hD : GridDirichlet S hM hR ΩD) {q : Cube S hM hR} {x : Site (SequenceAverages.N0 S)}
    (hx : x ∉ enl q 4) : hWDir S hM hR hD q x = 0 := by
  by_contra h0
  have h1 := dist_lt_of_hW_ne hM hR (q := q) (dir_cutoff_ne_zero hM hR hD h0)
  have hs := sM_pos (S := S) q.1
  apply hx
  show dist (S.ef x) (cubeC hM hR (q := q)) ≤ (((4 : ℕ) : ℝ) + 1) * sM S q.1
  push_cast
  linarith

/-! ### The clauses of `D_𝐔h²_□` -/

section DFactor

variable (hD : GridDirichlet S hM hR ΩD) (q : Cube S hM hR)

/-- `h_□²`. -/
abbrev h2D : Site (SequenceAverages.N0 S) → ℝ := fun x => hWDir S hM hR hD q x ^ 2

/-- **(W1), reading**: `D_𝐔h²_□f` depends on `f` on `□̃⁴` only. -/
lemma Dfac_reads (U : Config N (SequenceAverages.N0 S)) (f : Site (SequenceAverages.N0 S) → Mat) :
    D0L (PairConcrete.aC S) U (hmulL (h2D hD q) f) =
      D0L (PairConcrete.aC S) U (hmulL (h2D hD q) (fun x => if x ∈ enl q 4 then f x else 0)) := by
  congr 1
  funext x
  show (((h2D hD q x : ℝ)) : ℂ) • f x = (((h2D hD q x : ℝ)) : ℂ) • (if x ∈ enl q 4 then f x else 0)
  split_ifs with hx
  · rfl
  · simp [h2D, hWDir_zero_of_not_mem hD hx]

/-- **(W1), vanishing**: the source norm of `D_𝐔h²_□f` vanishes at the points outside `□̃⁴`. -/
lemma Dfac_van (hq : (toDomainsDirichlet S hM hR hD).InD q) (U : Config N (SequenceAverages.N0 S))
    (f : Site (SequenceAverages.N0 S) → Mat) (y : WalkLocal.Bp S) (hy : y.1 ∉ enl q 4) :
    WalkLocal.retainedBlockNorm U 0 (.source 4) (D0L (PairConcrete.aC S) U (hmulL (h2D hD q) f)) y = 0 := by
  refine le_antisymm (blk_source_le_of U 0 _ y le_rfl fun x hx => ?_) (source_nonneg U 0 _ y)
  have hz : ∀ μ, D0L (PairConcrete.aC S) U (hmulL (h2D hD q) f) μ x = 0 := fun μ => by
    obtain ⟨h1, h2⟩ := hWDir_zero_blk_far hD hq y hy hx μ
    show Dfw (PairConcrete.aC S) U μ (hmul (h2D hD q) f) x = 0
    rw [Dfw_hmul]
    simp [h2D, h1, h2]
  simp [hz]

/-- **(W1), bound**: `[D_𝐔h²_□f]_y ≤ (1 + 2K)N_y(f)`. -/
lemma Dfac_bound (hq : (toDomainsDirichlet S hM hR hD).InD q) {C : ℝ} (hC0 : 0 ≤ C)
    (hC : ∀ x y, |prof x - prof y| ≤ C * |x - y|) (U : Config N (SequenceAverages.N0 S)) (β : ℝ)
    (f : Site (SequenceAverages.N0 S) → Mat) (y : WalkLocal.Bp S) :
    WalkLocal.retainedBlockNorm U 0 (.source 4) (D0L (PairConcrete.aC S) U (hmulL (h2D hD q) f)) y ≤
      (1 + 2 * (776 * max C 3 * S.L + 3)) * WalkLocal.retainedBlockNorm U β (.field 1) (fun _ => f) y := by
  have hK : 0 ≤ 1 + 2 * (776 * max C 3 * S.L + 3) := by positivity
  refine blk_source_le_of U 0 _ y (mul_nonneg hK (field_nonneg U β _ y)) fun x hx => ?_
  refine (pi_norm_le_iff_of_nonneg (mul_nonneg hK (field_nonneg U β _ y))).2 fun μ => ?_
  exact Dh2_le hD hq hC0 hC U β f y hx μ

/-- **(W2), locality**: `D_𝐔h²_□` depends on the configuration on the bonds of `□̃⁹` only. -/
lemma Dfac_loc (U U' : Config N (SequenceAverages.N0 S))
    (hUU : ∀ μ x, x ∈ enl q 9 → x + unit _ μ ∈ enl q 9 → U μ x = U' μ x) :
    D0L (PairConcrete.aC S) U ∘ₗ hmulL (h2D hD q) = D0L (PairConcrete.aC S) U' ∘ₗ hmulL (h2D hD q) := by
  refine LinearMap.ext fun f => ?_
  funext μ x
  show Dfw (PairConcrete.aC S) U μ (hmul (h2D hD q) f) x = Dfw (PairConcrete.aC S) U' μ (hmul (h2D hD q) f) x
  unfold Dfw
  by_cases hz : hWDir S hM hR hD q (x + unit _ μ) = 0
  · have e : hmul (h2D hD q) f (x + unit _ μ) = 0 := by simp [hmul, h2D, hz]
    rw [e]; simp [Ad]
  · have h1 := dist_lt_of_hW_ne hM hR (q := q) (dir_cutoff_ne_zero hM hR hD hz)
    have h2 := dist_ef_add_unit x μ
    have h3 := dist_triangle (S.ef x) (S.ef (x + unit _ μ)) (cubeC hM hR (q := q))
    rw [dist_comm] at h2
    have hs := sM_pos (S := S) q.1
    have h12 := a0_le_sM (S := S) q.1 hM
    have hx9 : x ∈ enl q 9 := by
      show dist (S.ef x) (cubeC hM hR (q := q)) ≤ (((9 : ℕ) : ℝ) + 1) * sM S q.1
      push_cast; linarith
    have hx9' : x + unit _ μ ∈ enl q 9 := by
      show dist (S.ef (x + unit _ μ)) (cubeC hM hR (q := q)) ≤ (((9 : ℕ) : ℝ) + 1) * sM S q.1
      push_cast; linarith
    rw [hUU μ x hx9 hx9']

/-- **(W2), covariance**: `D_{𝐔^u}h²_□(Ad_uf) = Ad_u D_𝐔h²_□f`. -/
lemma Dfac_cov (U : Config N (SequenceAverages.N0 S)) (u : Site (SequenceAverages.N0 S) → GLN)
    (f : Site (SequenceAverages.N0 S) → Mat) :
    D0L (PairConcrete.aC S) (U.gauge u) (hmulL (h2D hD q) (fun x => Ad (u x) (f x))) =
      fun μ x => Ad (u x) (D0L (PairConcrete.aC S) U (hmulL (h2D hD q) f) μ x) := by
  have e : hmulL (h2D hD q) (fun x => Ad (u x) (f x)) = AdF0 u (hmulL (h2D hD q) f) := by
    funext x
    show (((h2D hD q x : ℝ)) : ℂ) • Ad (u x) (f x) = Ad (u x) ((((h2D hD q x : ℝ)) : ℂ) • f x)
    rw [Ad_smul]
  rw [e]
  exact D0_gauge (PairConcrete.aC S) U u (hmulL (h2D hD q) f)

/-- `Ad` at a bond of a moved configuration: `e^{iB}U Y U⁻¹e^{-iB}`. -/
lemma Ad_moveC_eq (U : Config N (SequenceAverages.N0 S)) (B : Form1 N (SequenceAverages.N0 S)) (μ : Fin 4)
    (x : Site (SequenceAverages.N0 S)) (Y : Mat) :
    Ad (AverageHolo.moveC U B μ x) Y = NormedSpace.exp (Complex.I • B μ x) *
      (((U μ x : GLN) : Mat) * Y * (((U μ x)⁻¹ : GLN) : Mat)) * NormedSpace.exp (-(Complex.I • B μ x)) := by
  show ((expU (Complex.I • B μ x) * U μ x : GLN) : Mat) * Y * (((expU (Complex.I • B μ x) * U μ x)⁻¹ : GLN) : Mat) = _
  rw [mul_inv_rev, Units.val_mul, Units.val_mul, expU_val, expU_inv_val]
  noncomm_ring

/-- **(W2), holomorphy**: `v ↦ D_{𝐔(v)}h²_□`, `𝐔(v) = e^{ia₀v₁}U`, is holomorphic. -/
lemma Dfac_holo (U : Config N (SequenceAverages.N0 S))
    (v : Form1 N (SequenceAverages.N0 S) × Form2 N (SequenceAverages.N0 S) × Form0 N (SequenceAverages.N0 S) ×
      Form1 N (SequenceAverages.N0 S)) :
    AnalyticAt ℂ (fun v' => LinearMap.toContinuousLinearMap
      (D0L (PairConcrete.aC S) (Quad.move U v').U ∘ₗ hmulL (h2D hD q))) v := by
  refine WalkLocal.triple_linear_family_analyticAt fun f => ?_
  refine AnalyticAt.pi fun μ => AnalyticAt.pi fun x => ?_
  have hlin : AnalyticAt ℂ (fun v' : Form1 N (SequenceAverages.N0 S) × Form2 N (SequenceAverages.N0 S) ×
      Form0 N (SequenceAverages.N0 S) × Form1 N (SequenceAverages.N0 S) =>
        Complex.I • ((((SequenceAverages.a0 S : ℝ) : ℂ) • v'.1) μ x)) v := by
    have h0 : AnalyticAt ℂ (fun v' : Form1 N (SequenceAverages.N0 S) × Form2 N (SequenceAverages.N0 S) ×
        Form0 N (SequenceAverages.N0 S) × Form1 N (SequenceAverages.N0 S) => v'.1 μ x) v :=
      ((ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Site (SequenceAverages.N0 S) => Mat) x).comp
        ((ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin 4 => Site (SequenceAverages.N0 S) → Mat) μ).comp
          (ContinuousLinearMap.fst ℂ _ _))).analyticAt v
    exact (h0.const_smul (c := ((SequenceAverages.a0 S : ℝ) : ℂ))).const_smul (c := Complex.I)
  have e : ∀ v' : Form1 N (SequenceAverages.N0 S) × Form2 N (SequenceAverages.N0 S) ×
      Form0 N (SequenceAverages.N0 S) × Form1 N (SequenceAverages.N0 S),
      (D0L (PairConcrete.aC S) (Quad.move U v').U ∘ₗ hmulL (h2D hD q)) f μ x =
        (PairConcrete.aC S)⁻¹ • (NormedSpace.exp (Complex.I • ((((SequenceAverages.a0 S : ℝ) : ℂ) • v'.1) μ x)) *
          (((U μ x : GLN) : Mat) * hmul (h2D hD q) f (x + unit _ μ) * (((U μ x)⁻¹ : GLN) : Mat)) *
            NormedSpace.exp (-(Complex.I • ((((SequenceAverages.a0 S : ℝ) : ℂ) • v'.1) μ x))) -
          hmul (h2D hD q) f x) := fun v' => by
    show Dfw (PairConcrete.aC S) (AverageHolo.moveC U (((SequenceAverages.a0 S : ℝ) : ℂ) • v'.1)) μ
      (hmul (h2D hD q) f) x = _
    unfold Dfw
    rw [Ad_moveC_eq]
  simp only [e]
  exact ((((NormedSpace.exp_analytic _).comp hlin).mul analyticAt_const).mul
    ((NormedSpace.exp_analytic _).comp hlin.neg) |>.sub analyticAt_const).const_smul
      (c := (PairConcrete.aC S)⁻¹)

end DFactor

/-- **The family `D_𝐔h²_□`** (`lem:local-units`(ii), first factor): with the walks `(□)`, a family of walk terms from
fields to sources with the constants `(1 + 2K, 0, δ)` for every `δ ≥ 0`, `K = 776max(C,3)L + 3` (uniform in `M_w`), on any
family of local domains. -/
theorem Dfac_family (hD : GridDirichlet S hM hR ΩD) (RW : ℕ) {G : GaugeGroup N} (𝔔 : DomFamily (S := S) (hM := hM) (hR := hR) (N := N))
    (β : ℝ) {C : ℝ} (hC0 : 0 ≤ C) (hC : ∀ x y, |prof x - prof y| ≤ C * |x - y|) {δ : ℝ} (hδ : 0 ≤ δ)
    (ω : {q : Cube S hM hR // (toDomainsDirichlet S hM hR hD).InD q} → RWalk hD RW)
    (hω : ∀ q, (ω q).cubes = [(q.1, 0)]) :
    IsWalkFamily G (fieldKind β) sourceKind1 𝔔 (1 + 2 * (776 * max C 3 * S.L + 3)) 0 δ ω
      (fun _ => 1 + 2 * (776 * max C 3 * S.L + 3))
      (fun q Φ => LinearMap.toContinuousLinearMap (D0L (PairConcrete.aC S) Φ.U ∘ₗ hmulL (h2D hD q.1))) := by
  have hK : 0 ≤ 1 + 2 * (776 * max C 3 * S.L + 3) := by positivity
  refine oneCube_family_self (fieldKind β) sourceKind1 𝔔 Subtype.val Subtype.val_injective ω hω _ hK 0 hδ
    (fun U f y => field_nonneg U β _ y) (fun q Φ _ f => ?_) (fun q Φ _ f y hy => ?_)
    (fun q Φ _ f y _ => ?_) (fun q Φ Φ' hEq => ?_) (fun q U v _ => Dfac_holo hD q.1 U v)
    (fun q Φ u _ _ _ f => ?_)
  · exact Dfac_reads hD q.1 Φ.U f
  · exact Dfac_van hD q.1 q.2 Φ.U f y hy
  · rw [zpow_zero, mul_one]
    exact Dfac_bound hD q.1 q.2 hC0 hC Φ.U β f y
  · show LinearMap.toContinuousLinearMap (D0L (PairConcrete.aC S) Φ.U ∘ₗ hmulL (h2D hD q.1)) =
      LinearMap.toContinuousLinearMap (D0L (PairConcrete.aC S) Φ'.U ∘ₗ hmulL (h2D hD q.1))
    rw [Dfac_loc hD q.1 Φ.U Φ'.U fun μ x hx hx' => (hEq.2.1 μ x hx hx').1]
  · exact Dfac_cov hD q.1 Φ.U u f

/-! ### The local factor `D^*_𝐔h²_□` -/

/-- **The backward difference through the forward one**: `D^*_{𝐔,μ}l(x) = -Ad_{W⁻¹}D_{𝐔,μ}l(x - e_μ)`,
`W = U_μ(x - e_μ)`. -/
lemma Dbw_eq_neg_Ad_Dfw {n : ℕ} [NeZero n] (a : ℂ) (U : Config N n) (μ : Fin 4) (l : Site n → Mat) (x : Site n) :
    Dbw a U μ l x = -Ad (U μ (x - unit n μ))⁻¹ (Dfw a U μ l (x - unit n μ)) := by
  unfold Dbw Dfw
  rw [sub_add_cancel, Ad_smul, Ad_sub]
  have h1 : Ad (U μ (x - unit n μ))⁻¹ (Ad (U μ (x - unit n μ)) (l x)) = l x := by
    rw [← Ad_mul, inv_mul_cancel]
    simp [Ad]
  rw [h1]
  show a⁻¹ • (Ad (U μ (x - unit n μ))⁻¹ (l (x - unit n μ)) - l x) = _
  rw [smul_sub, smul_sub, neg_sub]

/-- **The difference of `h_□²` across a bond, in the unit of the block**: for `x ∈ Δ(y)` and a neighbour `x'`,
`a₀⁻¹|h²(x') - h²(x)|·a₀a_y ≤ 2K`, `K = 776max(C,3)L + 3` (where the difference does not vanish, `y` has the scale at most
`j + 1`, `a₀a_y ≤ s_j`, and `|Δh| ≤ Ka₀/s_j`). -/
lemma h2_lip_ratio (hD : GridDirichlet S hM hR ΩD) {q : Cube S hM hR} (hq : (toDomainsDirichlet S hM hR hD).InD q)
    {C : ℝ} (hC0 : 0 ≤ C) (hC : ∀ x y, |prof x - prof y| ≤ C * |x - y|) (y : WalkLocal.Bp S)
    {x x' : Site (SequenceAverages.N0 S)} (hx : x ∈ SmallFieldBlocks.Blk S.toDomSeq (S.toDomSeq.sc y.1) y.1)
    (hxx' : (Blocks.dinf x' x : ℝ) ≤ 1) (hd : dist (S.ef x') (S.ef x) ≤ SequenceAverages.a0 S) :
    (SequenceAverages.a0 S)⁻¹ * |hWDir S hM hR hD q x' ^ 2 - hWDir S hM hR hD q x ^ 2| *
      (SequenceAverages.a0 S * WalkLocal.aB S y) ≤ 2 * (776 * max C 3 * S.L + 3) := by
  set K : ℝ := 776 * max C 3 * S.L + 3 with hK
  have hK0 : 0 ≤ K := by positivity
  have ha0 := SequenceAverages.a0_pos S
  have haB : 0 < SequenceAverages.a0 S * WalkLocal.aB S y := mul_pos ha0 (pow_pos (by exact_mod_cast S.Lpos) _)
  have hh : ∀ z, 0 ≤ hWDir S hM hR hD q z ∧ hWDir S hM hR hD q z ≤ 1 := fun z =>
    (toDomainsDirichlet S hM hR hD).pu_mem q (WalkBridge.lift S z)
  by_cases hz : hWDir S hM hR hD q x = 0 ∧ hWDir S hM hR hD q x' = 0
  · rw [hz.1, hz.2]; simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, sub_self, abs_zero,
      mul_zero, zero_mul]; positivity
  have hs := sM_pos (S := S) q.1
  have h12 := a0_le_sM (S := S) q.1 hM
  have hnear : dist (S.ef x) (cubeC hM hR (q := q)) ≤ 10 * sM S q.1 := by
    rcases not_and_or.1 hz with h0 | h0
    · have := dist_lt_of_hW_ne hM hR (q := q) (dir_cutoff_ne_zero hM hR hD h0)
      linarith
    · have h1 := dist_lt_of_hW_ne hM hR (q := q) (dir_cutoff_ne_zero hM hR hD h0)
      have h3 := dist_triangle (S.ef x) (S.ef x') (cubeC hM hR (q := q))
      rw [dist_comm (S.ef x) (S.ef x')] at h3
      linarith
  have hscx := WalkLocal.sc_le_of_near hM hR (inD_of_inDdir S hM hR hD hq) hnear
  have hscy : S.toDomSeq.sc y.1 ≤ (q.1 : ℕ) + 1 := by
    rw [← SFBounds.sc_of_mem_blk S y.2 hx]; exact hscx
  have hratio : SequenceAverages.a0 S * WalkLocal.aB S y ≤ (WalkBridge.toScales S hM hR).s q.1 := by
    show SequenceAverages.a0 S * (S.L : ℝ) ^ S.toDomSeq.sc y.1 ≤ ((S.L ^ S.mM : ℕ) : ℝ) * sp S.L S.k q.1
    have hmM : S.mM ≠ 0 := by
      intro h0; rw [h0, pow_zero] at hM; omega
    have hML : (S.L : ℝ) ≤ ((S.L ^ S.mM : ℕ) : ℝ) := by exact_mod_cast Nat.le_self_pow hmM S.L
    have hp : (S.L : ℝ) ^ S.toDomSeq.sc y.1 ≤ (S.L : ℝ) ^ ((q.1 : ℕ) + 1) :=
      pow_le_pow_right₀ (by exact_mod_cast S.Lpos) hscy
    have hsp : sp S.L S.k q.1 = (S.L : ℝ) ^ (q.1 : ℕ) * SequenceAverages.a0 S := rfl
    rw [hsp, pow_succ] at *
    have hLj : (0 : ℝ) ≤ (S.L : ℝ) ^ (q.1 : ℕ) := by positivity
    nlinarith [mul_le_mul_of_nonneg_left hML (mul_nonneg hLj ha0.le)]
  have hspos : 0 < (WalkBridge.toScales S hM hR).s q.1 := hs
  have hlip := hWDir_lip S hM hR hD hC0 hC q x' x
  have hlip' : |hWDir S hM hR hD q x' - hWDir S hM hR hD q x| ≤
      K / (WalkBridge.toScales S hM hR).s q.1 * SequenceAverages.a0 S := by
    refine hlip.trans ?_
    have : (0 : ℝ) ≤ K / (WalkBridge.toScales S hM hR).s q.1 := by positivity
    calc K / (WalkBridge.toScales S hM hR).s q.1 * ((Blocks.dinf x' x : ℝ) * eta S.L S.k)
        ≤ K / (WalkBridge.toScales S hM hR).s q.1 * (1 * eta S.L S.k) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hxx' (eta_pos S.Lpos).le) this
      _ = _ := by rw [one_mul]
  have hsq : |hWDir S hM hR hD q x' ^ 2 - hWDir S hM hR hD q x ^ 2| ≤
      2 * |hWDir S hM hR hD q x' - hWDir S hM hR hD q x| := by
    have e : hWDir S hM hR hD q x' ^ 2 - hWDir S hM hR hD q x ^ 2 =
        (hWDir S hM hR hD q x' - hWDir S hM hR hD q x) * (hWDir S hM hR hD q x' + hWDir S hM hR hD q x) := by ring
    rw [e, abs_mul]
    have ha := hh x'
    have hb := hh x
    have : |hWDir S hM hR hD q x' + hWDir S hM hR hD q x| ≤ 2 := by
      rw [abs_le]; constructor <;> linarith [ha.1, ha.2, hb.1, hb.2]
    nlinarith [abs_nonneg (hWDir S hM hR hD q x' - hWDir S hM hR hD q x)]
  calc (SequenceAverages.a0 S)⁻¹ * |hWDir S hM hR hD q x' ^ 2 - hWDir S hM hR hD q x ^ 2| *
        (SequenceAverages.a0 S * WalkLocal.aB S y)
      ≤ (SequenceAverages.a0 S)⁻¹ * (2 * (K / (WalkBridge.toScales S hM hR).s q.1 * SequenceAverages.a0 S)) *
          (WalkBridge.toScales S hM hR).s q.1 := by
        gcongr
        exact hsq.trans (by linarith)
    _ = 2 * K := by field_simp

/-- `D^*_{𝐔,μ}(hl)(x) = h(x-e_μ)D^*_{𝐔,μ}l(x) + a⁻¹(h(x-e_μ) - h(x))l(x)`. -/
lemma Dbw_hmul {n : ℕ} [NeZero n] (a : ℂ) (U : Config N n) (μ : Fin 4) (h : Site n → ℝ) (l : Site n → Mat)
    (x : Site n) :
    Dbw a U μ (hmul h l) x = ((h (x - unit n μ) : ℝ) : ℂ) • Dbw a U μ l x +
      a⁻¹ • ((((h (x - unit n μ) - h x : ℝ)) : ℂ) • l x) := by
  simp only [Dbw, hmul, Ad_smul, Complex.ofReal_sub]
  module

/-- **The blocks of the points outside `□̃⁴` are at the distance at least `s_j` from the centre** (the first part of
`hWDir_zero_blk_far`). -/
lemma blk_far_dist (hD : GridDirichlet S hM hR ΩD) {q : Cube S hM hR} (hq : (toDomainsDirichlet S hM hR hD).InD q)
    (y : WalkLocal.Bp S) (hy : y.1 ∉ enl q 4) {x : Site (SequenceAverages.N0 S)}
    (hx : x ∈ SmallFieldBlocks.Blk S.toDomSeq (S.toDomSeq.sc y.1) y.1) :
    sM S q.1 ≤ dist (S.ef x) (cubeC hM hR (q := q)) := by
  have ha0 := SequenceAverages.a0_pos S
  by_contra hlt
  push_neg at hlt
  have hscx := sc_le_of_near hD hq hlt
  have hscy : S.toDomSeq.sc y.1 ≤ (q.1 : ℕ) + 1 := by rw [← SFBounds.sc_of_mem_blk S y.2 hx]; exact hscx
  have hd := SFBounds.dinf_lt_of_blk S hx
  have hxy : dist (S.ef x) (S.ef y.1) < (S.L : ℝ) ^ S.toDomSeq.sc y.1 * SequenceAverages.a0 S := by
    rw [dist_eq_norm]
    show ‖emb S.L S.k S.mT x - emb S.L S.k S.mT y.1‖ < _
    rw [norm_emb_sub S.Lpos (N0_eq S)]
    exact mul_lt_mul_of_pos_right hd (eta_pos S.Lpos)
  have hmM : S.mM ≠ 0 := by
    intro h0; rw [h0, pow_zero] at hM; omega
  have hML : (S.L : ℝ) ≤ ((S.L ^ S.mM : ℕ) : ℝ) := by exact_mod_cast Nat.le_self_pow hmM S.L
  have hp : (S.L : ℝ) ^ S.toDomSeq.sc y.1 ≤ (S.L : ℝ) ^ ((q.1 : ℕ) + 1) :=
    pow_le_pow_right₀ (by exact_mod_cast S.Lpos) hscy
  have hsp : sM S q.1 = ((S.L ^ S.mM : ℕ) : ℝ) * ((S.L : ℝ) ^ (q.1 : ℕ) * SequenceAverages.a0 S) := rfl
  have hblk : (S.L : ℝ) ^ S.toDomSeq.sc y.1 * SequenceAverages.a0 S ≤ sM S q.1 := by
    rw [hsp]
    calc (S.L : ℝ) ^ S.toDomSeq.sc y.1 * SequenceAverages.a0 S ≤ (S.L : ℝ) ^ ((q.1 : ℕ) + 1) *
          SequenceAverages.a0 S := mul_le_mul_of_nonneg_right hp ha0.le
      _ = (S.L : ℝ) * ((S.L : ℝ) ^ (q.1 : ℕ) * SequenceAverages.a0 S) := by ring
      _ ≤ ((S.L ^ S.mM : ℕ) : ℝ) * ((S.L : ℝ) ^ (q.1 : ℕ) * SequenceAverages.a0 S) :=
        mul_le_mul_of_nonneg_right hML (by positivity)
  have hyf : (((4 : ℕ) : ℝ) + 1) * sM S q.1 < dist (S.ef y.1) (cubeC hM hR (q := q)) := by
    by_contra h; push_neg at h; exact hy h
  have htri := dist_triangle (S.ef y.1) (S.ef x) (cubeC hM hR (q := q))
  rw [dist_comm (S.ef y.1) (S.ef x)] at htri
  push_cast at hyf
  have hs := sM_pos (S := S) q.1
  linarith

/-- `h_□` vanishes at the backward neighbours of the sites of the blocks of the points outside `□̃⁴`. -/
lemma hWDir_zero_blk_far_sub (hD : GridDirichlet S hM hR ΩD) {q : Cube S hM hR}
    (hq : (toDomainsDirichlet S hM hR hD).InD q) (y : WalkLocal.Bp S) (hy : y.1 ∉ enl q 4)
    {x : Site (SequenceAverages.N0 S)} (hx : x ∈ SmallFieldBlocks.Blk S.toDomSeq (S.toDomSeq.sc y.1) y.1)
    (μ : Fin 4) : hWDir S hM hR hD q (x - unit _ μ) = 0 := by
  have hfar := blk_far_dist hD hq y hy hx
  have h12 := a0_le_sM (S := S) q.1 hM
  have hs := sM_pos (S := S) q.1
  by_contra h0
  have h1 := dist_lt_of_hW_ne hM hR (q := q) (dir_cutoff_ne_zero hM hR hD h0)
  have h2 := dist_ef_add_unit (x - unit _ μ) μ
  rw [sub_add_cancel] at h2
  have h3 := dist_triangle (S.ef x) (S.ef (x - unit _ μ)) (cubeC hM hR (q := q))
  linarith

/-- `‖F‖_{∞,X} ≤ M` for `M ≥ 0` bounding the values on `X`. -/
lemma supSet_le_of {ι : Type*} [Fintype ι] (F : ι → Site (SequenceAverages.N0 S) → Mat)
    (X : Set (Site (SequenceAverages.N0 S))) {M : ℝ} (hM0 : 0 ≤ M) (h : ∀ x ∈ X, ‖fun i => F i x‖ ≤ M) :
    supSet F X ≤ M :=
  Real.sSup_le (fun t ⟨x, hx, ht⟩ => ht ▸ h x hx) hM0

lemma supSet_nonneg {ι : Type*} [Fintype ι] (F : ι → Site (SequenceAverages.N0 S) → Mat)
    (X : Set (Site (SequenceAverages.N0 S))) : 0 ≤ supSet F X :=
  Real.sSup_nonneg fun t ⟨_, _, ht⟩ => ht ▸ norm_nonneg _

/-- **The backward difference where `h_□(x - e_μ) = 0`**: `‖D^*_{𝐔,μ}(h²A_μ)(x)‖ ≤ 2KN_y(A)`. -/
lemma Dsh2_le_zero (hD : GridDirichlet S hM hR ΩD) {q : Cube S hM hR} (hq : (toDomainsDirichlet S hM hR hD).InD q)
    {C : ℝ} (hC0 : 0 ≤ C) (hC : ∀ x y, |prof x - prof y| ≤ C * |x - y|) (U : Config N (SequenceAverages.N0 S))
    (β : ℝ) (A : Form1 N (SequenceAverages.N0 S)) (y : WalkLocal.Bp S) {x : Site (SequenceAverages.N0 S)}
    (hx : x ∈ SmallFieldBlocks.Blk S.toDomSeq (S.toDomSeq.sc y.1) y.1) (μ : Fin 4)
    (h0 : hWDir S hM hR hD q (x - unit _ μ) = 0) :
    ‖Dbw (PairConcrete.aC S) U μ (hmul (h2D hD q) (A μ)) x‖ ≤
      2 * (776 * max C 3 * S.L + 3) * WalkLocal.retainedBlockNorm U β (.field 4) A y := by
  have ha0 := SequenceAverages.a0_pos S
  have hxx : x - unit _ μ + unit _ μ = x := sub_add_cancel _ _
  have hdx : dist (S.ef (x - unit _ μ)) (S.ef x) ≤ SequenceAverages.a0 S := by
    have := dist_ef_add_unit (x - unit _ μ) μ
    rw [hxx, dist_comm] at this; exact this
  have hdinf : (Blocks.dinf (x - unit _ μ) x : ℝ) ≤ 1 := by
    have := dinf_add_unit (x - unit _ μ) μ
    rw [hxx, Blocks.dinf_comm] at this
    exact_mod_cast this
  rw [Dbw_hmul]
  have hz : (((h2D hD q (x - unit _ μ) : ℝ) : ℂ)) • Dbw (PairConcrete.aC S) U μ (A μ) x = 0 := by
    simp [h2D, h0]
  rw [hz, zero_add]
  have hb := blk_field_le U β (k := 4) A y hx
  have hAx : ‖A μ x‖ ≤ SequenceAverages.a0 S * WalkLocal.aB S y * WalkLocal.retainedBlockNorm U β (.field 4) A y := by
    have haB : 0 < SequenceAverages.a0 S * WalkLocal.aB S y := mul_pos ha0 (pow_pos (by exact_mod_cast S.Lpos) _)
    have h1 : ‖A μ x‖ ≤ ‖fun i => A i x‖ := norm_le_pi_norm (fun i => A i x) μ
    have h2 := norm_nonneg (fun j : Fin 4 × Fin 4 => Dfw ((SequenceAverages.a0 S : ℝ) : ℂ) U j.2 (A j.1) x)
    have h3 : (SequenceAverages.a0 S * WalkLocal.aB S y)⁻¹ * ‖fun i => A i x‖ ≤
        WalkLocal.retainedBlockNorm U β (.field 4) A y := by linarith
    rw [inv_mul_le_iff₀ haB] at h3
    linarith
  have hr := h2_lip_ratio hD hq hC0 hC y hx hdinf hdx
  rw [norm_smul, norm_smul, norm_inv, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs,
    Real.norm_eq_abs, abs_of_pos ha0]
  have hN := field_nonneg U β A y
  calc (SequenceAverages.a0 S)⁻¹ * (|h2D hD q (x - unit _ μ) - h2D hD q x| * ‖A μ x‖)
      ≤ (SequenceAverages.a0 S)⁻¹ * (|h2D hD q (x - unit _ μ) - h2D hD q x| *
          (SequenceAverages.a0 S * WalkLocal.aB S y * WalkLocal.retainedBlockNorm U β (.field 4) A y)) := by
        gcongr
    _ = (SequenceAverages.a0 S)⁻¹ * |hWDir S hM hR hD q (x - unit _ μ) ^ 2 - hWDir S hM hR hD q x ^ 2| *
          (SequenceAverages.a0 S * WalkLocal.aB S y) * WalkLocal.retainedBlockNorm U β (.field 4) A y := by
        simp only [h2D]; ring
    _ ≤ 2 * (776 * max C 3 * S.L + 3) * WalkLocal.retainedBlockNorm U β (.field 4) A y :=
        mul_le_mul_of_nonneg_right hr hN

/-- **The neighbouring block of a backward bond**: for `x ∈ Δ(y)` with `x - e_μ` within `s_j` of the centre of `□`, the point `y' = bc(x - e_μ)`
lies in `□̃⁴` and `d(y, y') ≤ 4L(L + 2)` (`dF_le_near` with `c = L + 2`; the scales of neighbouring sites differ by at
most `1`, `DomSeq.far`). -/
lemma bc_near (hD : GridDirichlet S hM hR ΩD) {q : Cube S hM hR} (hq : (toDomainsDirichlet S hM hR hD).InD q)
    (y : WalkLocal.Bp S) {x : Site (SequenceAverages.N0 S)}
    (hx : x ∈ SmallFieldBlocks.Blk S.toDomSeq (S.toDomSeq.sc y.1) y.1) (μ : Fin 4)
    (hzc : dist (S.ef (x - unit _ μ)) (cubeC hM hR (q := q)) < sM S q.1) :
    SmallFieldBlocks.bc S.toDomSeq (x - unit _ μ) ∈ enl q 4 ∧
      S.dF y.1 (SmallFieldBlocks.bc S.toDomSeq (x - unit _ μ)) ≤ 4 * S.L * (S.L + 2) := by
  set z := x - unit _ μ with hzdef
  set y' := SmallFieldBlocks.bc S.toDomSeq z with hy'
  have hL1 : (1 : ℝ) ≤ S.L := by exact_mod_cast S.Lpos
  have ha0 := SequenceAverages.a0_pos S
  have hs := sM_pos (S := S) q.1
  have h12 := a0_le_sM (S := S) q.1 hM
  have hscz : S.toDomSeq.sc z ≤ (q.1 : ℕ) + 1 :=
    WalkLocal.sc_le_of_near hM hR (inD_of_inDdir S hM hR hD hq) (by linarith)
  have hzb := SFBounds.mem_blk_bc S z
  have hscy' : S.toDomSeq.sc y' = S.toDomSeq.sc z := (SFBounds.sc_of_mem_blk S (SFBounds.bc_mem_detB S z) hzb).symm
  have hd1 := SFBounds.dinf_lt_of_blk S hzb
  have hmM : S.mM ≠ 0 := by
    intro h; rw [h, pow_zero] at hM; omega
  have hML : (S.L : ℝ) ≤ ((S.L ^ S.mM : ℕ) : ℝ) := by exact_mod_cast Nat.le_self_pow hmM S.L
  have hsp : sM S q.1 = ((S.L ^ S.mM : ℕ) : ℝ) * ((S.L : ℝ) ^ (q.1 : ℕ) * SequenceAverages.a0 S) := rfl
  constructor
  · -- `y' ∈ □̃⁴`
    have hyz : dist (S.ef y') (S.ef z) < (S.L : ℝ) ^ S.toDomSeq.sc y' * SequenceAverages.a0 S := by
      rw [dist_eq_norm]
      show ‖emb S.L S.k S.mT y' - emb S.L S.k S.mT z‖ < _
      rw [norm_emb_sub S.Lpos (N0_eq S), Blocks.dinf_comm]
      exact mul_lt_mul_of_pos_right hd1 (eta_pos S.Lpos)
    have hp : (S.L : ℝ) ^ S.toDomSeq.sc y' * SequenceAverages.a0 S ≤ sM S q.1 := by
      rw [hscy', hsp]
      calc (S.L : ℝ) ^ S.toDomSeq.sc z * SequenceAverages.a0 S ≤ (S.L : ℝ) ^ ((q.1 : ℕ) + 1) *
            SequenceAverages.a0 S :=
          mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hL1 hscz) ha0.le
        _ = (S.L : ℝ) * ((S.L : ℝ) ^ (q.1 : ℕ) * SequenceAverages.a0 S) := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_right hML (by positivity)
    show dist (S.ef y') (cubeC hM hR (q := q)) ≤ (((4 : ℕ) : ℝ) + 1) * sM S q.1
    have := dist_triangle (S.ef y') (S.ef z) (cubeC hM hR (q := q))
    push_cast
    linarith
  · -- `d(y, y') ≤ 4L(L + 2)`
    have hxz : (Blocks.dinf x z : ℝ) ≤ 1 := by
      have := dinf_add_unit z μ
      rw [hzdef, sub_add_cancel] at this
      exact_mod_cast this
    have hRM1 : (1 : ℝ) ≤ ((S.R * S.L ^ S.mM : ℕ) : ℝ) := by
      have := S.Lpos
      exact_mod_cast Nat.one_le_iff_ne_zero.2 (Nat.mul_ne_zero (by omega) (pow_ne_zero _ (by omega)))
    have hadj : S.toDomSeq.sc z ≤ S.toDomSeq.sc x + 1 := by
      by_contra h
      have hf := S.toDomSeq.far (x := x) (x' := z) (by omega)
      have h1 : (1 : ℝ) ≤ S.toDomSeq.RM * (S.L : ℝ) ^ (S.toDomSeq.sc z - 1) := by
        have : (1 : ℝ) ≤ (S.L : ℝ) ^ (S.toDomSeq.sc z - 1) := one_le_pow₀ hL1
        have hRMe : S.toDomSeq.RM = ((S.R * S.L ^ S.mM : ℕ) : ℝ) := rfl
        rw [hRMe]
        nlinarith
      have : S.toDomSeq.L = S.L := rfl
      rw [this] at hf
      linarith
    have hscx : S.toDomSeq.sc x = S.toDomSeq.sc y.1 := SFBounds.sc_of_mem_blk S y.2 hx
    have hdxy := SFBounds.dinf_lt_of_blk S hx
    have hLy : (1 : ℝ) ≤ (S.L : ℝ) ^ S.toDomSeq.sc y.1 := one_le_pow₀ hL1
    have hzy' : (Blocks.dinf z y' : ℝ) < (S.L : ℝ) * (S.L : ℝ) ^ S.toDomSeq.sc y.1 := by
      calc (Blocks.dinf z y' : ℝ) < (S.L : ℝ) ^ S.toDomSeq.sc y' := hd1
        _ ≤ (S.L : ℝ) ^ (S.toDomSeq.sc y.1 + 1) := by
          rw [hscy', ← hscx]; exact pow_le_pow_right₀ hL1 hadj
        _ = _ := by ring
    have hdyy : (Blocks.dinf y.1 y' : ℝ) < (S.L + 2) * (S.L : ℝ) ^ S.toDomSeq.sc y.1 := by
      have t1 := Blocks.dinf_triangle y.1 x y'
      have t2 := Blocks.dinf_triangle x z y'
      have t1' : (Blocks.dinf y.1 y' : ℝ) ≤ Blocks.dinf y.1 x + Blocks.dinf x y' := by exact_mod_cast t1
      have t2' : (Blocks.dinf x y' : ℝ) ≤ Blocks.dinf x z + Blocks.dinf z y' := by exact_mod_cast t2
      rw [Blocks.dinf_comm y.1 x] at t1'
      nlinarith
    have hRM : (S.L + 2 : ℝ) * S.L ≤ ((S.R * S.L ^ S.mM : ℕ) : ℝ) := by
      have hR' : (12 * S.L : ℝ) ≤ S.R := by exact_mod_cast hR
      have hML' : (S.L : ℝ) ≤ (S.L : ℝ) ^ S.mM := by exact_mod_cast hML
      have hprod := mul_le_mul hR' hML' (by positivity) (by positivity)
      push_cast
      nlinarith
    have hdF := S.dF_le_near hRM y.1 y' hdyy
    have hd14 : (Blocks.d1 y.1 y' : ℝ) ≤ 4 * Blocks.dinf y.1 y' := by exact_mod_cast S.d1_le_four_dinf y.1 y'
    have hpow : (S.L : ℝ) ^ S.toDomSeq.sc y.1 ≤ S.L * (S.L : ℝ) ^ (S.toDomSeq.sc y.1 - 1) := by
      rcases Nat.eq_zero_or_pos (S.toDomSeq.sc y.1) with h | h
      · rw [h, Nat.zero_sub, pow_zero, mul_one]; exact hL1
      · rw [← pow_succ', Nat.sub_add_cancel h]
    have hpos : (0 : ℝ) < (S.L : ℝ) ^ (S.toDomSeq.sc y.1 - 1) := pow_pos (by linarith) _
    calc S.dF y.1 y' ≤ (Blocks.d1 y.1 y' : ℝ) / (S.L : ℝ) ^ (S.toDomSeq.sc y.1 - 1) := hdF
      _ ≤ 4 * ((S.L + 2) * (S.L : ℝ) ^ S.toDomSeq.sc y.1) / (S.L : ℝ) ^ (S.toDomSeq.sc y.1 - 1) := by
          gcongr; linarith
      _ ≤ 4 * ((S.L + 2) * (S.L * (S.L : ℝ) ^ (S.toDomSeq.sc y.1 - 1))) /
            (S.L : ℝ) ^ (S.toDomSeq.sc y.1 - 1) := by gcongr
      _ = 4 * S.L * (S.L + 2) := by field_simp

/-- **The pointwise bound of `D^*_{𝐔,μ}h²_□`** at a site `x` of `Δ(y)`, for a quadruple small on `□̃⁹`:
`‖D^*_{𝐔,μ}(h²A_μ)(x)‖ ≤ 2N_{y'}(A) + 2KN_y(A)`, `y' = bc(x - e_μ)`: the first term is `-h²(x-e_μ)Ad_{W⁻¹}D_{𝐔,μ}A_μ(x-e_μ)`,
`W` the transport of the bond `(x - e_μ, x)` of `□̃⁹` where it does not vanish (`qSmall_Ad_le`); the second is
`h2_lip_ratio`. -/
lemma Dsh2_le (hD : GridDirichlet S hM hR ΩD) {q : Cube S hM hR} (hq : (toDomainsDirichlet S hM hR hD).InD q)
    {C : ℝ} (hC0 : 0 ≤ C) (hC : ∀ x y, |prof x - prof y| ≤ C * |x - y|) {G : GaugeGroup N} {c : ℝ}
    (hc : c ≤ 1 / 4) {Φ : Quad S N} (hΦ : Φ ∈ QSmall G c 9 q) (β : ℝ) (A : Form1 N (SequenceAverages.N0 S))
    (y : WalkLocal.Bp S) {x : Site (SequenceAverages.N0 S)}
    (hx : x ∈ SmallFieldBlocks.Blk S.toDomSeq (S.toDomSeq.sc y.1) y.1) (μ : Fin 4) :
    ‖Dbw (PairConcrete.aC S) Φ.U μ (hmul (h2D hD q) (A μ)) x‖ ≤
      2 * WalkLocal.retainedBlockNorm Φ.U β (.field 4) A
          ⟨SmallFieldBlocks.bc S.toDomSeq (x - unit _ μ), SFBounds.bc_mem_detB S _⟩ +
        2 * (776 * max C 3 * S.L + 3) * WalkLocal.retainedBlockNorm Φ.U β (.field 4) A y := by
  set y' : WalkLocal.Bp S := ⟨SmallFieldBlocks.bc S.toDomSeq (x - unit _ μ), SFBounds.bc_mem_detB S _⟩ with hy'
  have ha0 := SequenceAverages.a0_pos S
  have hh : ∀ z, 0 ≤ hWDir S hM hR hD q z ∧ hWDir S hM hR hD q z ≤ 1 := fun z =>
    (toDomainsDirichlet S hM hR hD).pu_mem q (WalkBridge.lift S z)
  have hxx : x - unit _ μ + unit _ μ = x := sub_add_cancel _ _
  have hdx : dist (S.ef (x - unit _ μ)) (S.ef x) ≤ SequenceAverages.a0 S := by
    have := dist_ef_add_unit (x - unit _ μ) μ
    rw [hxx, dist_comm] at this; exact this
  have hdinf : (Blocks.dinf (x - unit _ μ) x : ℝ) ≤ 1 := by
    have := dinf_add_unit (x - unit _ μ) μ
    rw [hxx, Blocks.dinf_comm] at this
    exact_mod_cast this
  rw [Dbw_hmul]
  refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
  · -- the transported backward difference
    by_cases h0 : hWDir S hM hR hD q (x - unit _ μ) = 0
    · simp only [h2D, h0, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, Complex.ofReal_zero, zero_smul,
        norm_zero]
      exact mul_nonneg (by norm_num) (field_nonneg _ _ _ _)
    have hs := sM_pos (S := S) q.1
    have h12 := a0_le_sM (S := S) q.1 hM
    have h1 := dist_lt_of_hW_ne hM hR (q := q) (dir_cutoff_ne_zero hM hR hD h0)
    have hz : x - unit _ μ ∈ enl q 9 := by
      show dist (S.ef (x - unit _ μ)) (cubeC hM hR (q := q)) ≤ (((9 : ℕ) : ℝ) + 1) * sM S q.1
      push_cast; linarith
    have hz' : x - unit _ μ + unit _ μ ∈ enl q 9 := by
      rw [hxx]
      show dist (S.ef x) (cubeC hM hR (q := q)) ≤ (((9 : ℕ) : ℝ) + 1) * sM S q.1
      have h3 := dist_triangle (S.ef x) (S.ef (x - unit _ μ)) (cubeC hM hR (q := q))
      rw [dist_comm (S.ef x) (S.ef (x - unit _ μ))] at h3
      push_cast; linarith
    have hAd := (qSmall_Ad_le hc hΦ hz hz' (Dfw (PairConcrete.aC S) Φ.U μ (A μ) (x - unit _ μ))).2
    have hDf : ‖Dfw (PairConcrete.aC S) Φ.U μ (A μ) (x - unit _ μ)‖ ≤
        WalkLocal.retainedBlockNorm Φ.U β (.field 4) A y' := by
      have hb := blk_field_le Φ.U β (k := 4) A y' (SFBounds.mem_blk_bc S (x - unit _ μ))
      have hp : ‖Dfw (PairConcrete.aC S) Φ.U μ (A μ) (x - unit _ μ)‖ ≤ ‖fun j : Fin 4 × Fin 4 =>
          Dfw ((SequenceAverages.a0 S : ℝ) : ℂ) Φ.U j.2 (A j.1) (x - unit _ μ)‖ :=
        norm_le_pi_norm (fun j : Fin 4 × Fin 4 => Dfw ((SequenceAverages.a0 S : ℝ) : ℂ) Φ.U j.2 (A j.1)
          (x - unit _ μ)) (μ, μ)
      have hv := mul_nonneg (inv_nonneg.2 (mul_pos ha0 (pow_pos (show (0 : ℝ) < S.L by exact_mod_cast S.Lpos)
        (S.toDomSeq.sc y'.1))).le) (norm_nonneg (fun i => A i (x - unit _ μ)))
      have : WalkLocal.aB S y' = (S.L : ℝ) ^ S.toDomSeq.sc y'.1 := rfl
      rw [this] at hb
      linarith
    rw [norm_smul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (by unfold h2D; positivity),
      Dbw_eq_neg_Ad_Dfw, norm_neg]
    have hle1 : h2D hD q (x - unit _ μ) ≤ 1 := pow_le_one₀ (hh _).1 (hh _).2
    calc h2D hD q (x - unit _ μ) * ‖Ad (Φ.U μ (x - unit _ μ))⁻¹ (Dfw (PairConcrete.aC S) Φ.U μ (A μ)
          (x - unit _ μ))‖ ≤ 1 * (2 * ‖Dfw (PairConcrete.aC S) Φ.U μ (A μ) (x - unit _ μ)‖) :=
          mul_le_mul hle1 hAd (norm_nonneg _) zero_le_one
      _ ≤ 2 * WalkLocal.retainedBlockNorm Φ.U β (.field 4) A y' := by linarith
  · -- the difference of `h²`
    have hb := blk_field_le Φ.U β (k := 4) A y hx
    have hAx : ‖A μ x‖ ≤ SequenceAverages.a0 S * WalkLocal.aB S y * WalkLocal.retainedBlockNorm Φ.U β (.field 4) A y := by
      have haB : 0 < SequenceAverages.a0 S * WalkLocal.aB S y := mul_pos ha0 (pow_pos (by exact_mod_cast S.Lpos) _)
      have h1 : ‖A μ x‖ ≤ ‖fun i => A i x‖ := norm_le_pi_norm (fun i => A i x) μ
      have h2 := norm_nonneg (fun j : Fin 4 × Fin 4 => Dfw ((SequenceAverages.a0 S : ℝ) : ℂ) Φ.U j.2 (A j.1) x)
      have h3 : (SequenceAverages.a0 S * WalkLocal.aB S y)⁻¹ * ‖fun i => A i x‖ ≤
          WalkLocal.retainedBlockNorm Φ.U β (.field 4) A y := by linarith
      rw [inv_mul_le_iff₀ haB] at h3
      linarith
    have hr := h2_lip_ratio hD hq hC0 hC y hx hdinf hdx
    rw [norm_smul, norm_smul, norm_inv, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs,
      Real.norm_eq_abs, abs_of_pos ha0]
    have hN := field_nonneg Φ.U β A y
    calc (SequenceAverages.a0 S)⁻¹ * (|h2D hD q (x - unit _ μ) - h2D hD q x| * ‖A μ x‖)
        ≤ (SequenceAverages.a0 S)⁻¹ * (|h2D hD q (x - unit _ μ) - h2D hD q x| *
            (SequenceAverages.a0 S * WalkLocal.aB S y * WalkLocal.retainedBlockNorm Φ.U β (.field 4) A y)) := by
          gcongr
      _ = (SequenceAverages.a0 S)⁻¹ * |hWDir S hM hR hD q (x - unit _ μ) ^ 2 - hWDir S hM hR hD q x ^ 2| *
            (SequenceAverages.a0 S * WalkLocal.aB S y) * WalkLocal.retainedBlockNorm Φ.U β (.field 4) A y := by
          simp only [h2D]; ring
      _ ≤ 2 * (776 * max C 3 * S.L + 3) * WalkLocal.retainedBlockNorm Φ.U β (.field 4) A y :=
          mul_le_mul_of_nonneg_right hr hN

/-- **The pointwise bound of `D^*_{𝐔,μ}h²_□` by the neighbouring blocks**: `‖D^*_{𝐔,μ}(h²A_μ)(x)‖ ≤ (2 + 2K)M` at the
sites of `Δ(y)` if `N_y(A) ≤ M` and `N_{y'}(A) ≤ M` at the points `y'` of `□̃⁴` with `d(y, y') ≤ 4L(L + 2)`: where
`h_□(x - e_μ) = 0` by `Dsh2_le_zero`, elsewhere by `Dsh2_le` with `y' = bc(x - e_μ)` (`bc_near`). -/
lemma Dsh2_le_of (hD : GridDirichlet S hM hR ΩD) {q : Cube S hM hR} (hq : (toDomainsDirichlet S hM hR hD).InD q)
    {C : ℝ} (hC0 : 0 ≤ C) (hC : ∀ x y, |prof x - prof y| ≤ C * |x - y|) {G : GaugeGroup N} {c : ℝ}
    (hc : c ≤ 1 / 4) {Φ : Quad S N} (hΦ : Φ ∈ QSmall G c 9 q) (β : ℝ) (A : Form1 N (SequenceAverages.N0 S))
    (y : WalkLocal.Bp S) {x : Site (SequenceAverages.N0 S)}
    (hx : x ∈ SmallFieldBlocks.Blk S.toDomSeq (S.toDomSeq.sc y.1) y.1) (μ : Fin 4) {M : ℝ}
    (hMy : WalkLocal.retainedBlockNorm Φ.U β (.field 4) A y ≤ M)
    (hMn : ∀ y' : WalkLocal.Bp S, y'.1 ∈ enl q 4 → S.dF y.1 y'.1 ≤ 4 * S.L * (S.L + 2) →
      WalkLocal.retainedBlockNorm Φ.U β (.field 4) A y' ≤ M) :
    ‖Dbw (PairConcrete.aC S) Φ.U μ (hmul (h2D hD q) (A μ)) x‖ ≤ (2 + 2 * (776 * max C 3 * S.L + 3)) * M := by
  have hM0 : 0 ≤ M := (field_nonneg Φ.U β A y).trans hMy
  have hK : 0 ≤ 2 * (776 * max C 3 * S.L + 3) := by positivity
  have hKM := mul_le_mul_of_nonneg_left hMy hK
  by_cases h0 : hWDir S hM hR hD q (x - unit _ μ) = 0
  · have h1 := Dsh2_le_zero hD hq hC0 hC Φ.U β A y hx μ h0
    linarith
  · obtain ⟨hy4, hd⟩ := bc_near hD hq y hx μ
      ((dist_lt_of_hW_ne hM hR (q := q) (dir_cutoff_ne_zero hM hR hD h0)).trans (by linarith [sM_pos (S := S) q.1]))
    have h1 := Dsh2_le hD hq hC0 hC hc hΦ β A y hx μ
    have h2 := hMn ⟨_, SFBounds.bc_mem_detB S _⟩ hy4 hd
    linarith

section DsFactor

variable (hD : GridDirichlet S hM hR ΩD) (q : Cube S hM hR)

/-- **(W1), bound**: `‖D^*_𝐔h²_□A‖_{∞,Δ(y)} ≤ 4(2 + 2K)M` under the hypotheses of `Dsh2_le_of`. -/
lemma Dsfac_bound (hq : (toDomainsDirichlet S hM hR hD).InD q) {C : ℝ} (hC0 : 0 ≤ C)
    (hC : ∀ x y, |prof x - prof y| ≤ C * |x - y|) {G : GaugeGroup N} {c : ℝ} (hc : c ≤ 1 / 4) {Φ : Quad S N}
    (hΦ : Φ ∈ QSmall G c 9 q) (β : ℝ) (A : Form1 N (SequenceAverages.N0 S)) (y : WalkLocal.Bp S) {M : ℝ}
    (hMy : WalkLocal.retainedBlockNorm Φ.U β (.field 4) A y ≤ M)
    (hMn : ∀ y' : WalkLocal.Bp S, y'.1 ∈ enl q 4 → S.dF y.1 y'.1 ≤ 4 * S.L * (S.L + 2) →
      WalkLocal.retainedBlockNorm Φ.U β (.field 4) A y' ≤ M) :
    supSet (fun _ : Unit => Ds1L (PairConcrete.aC S) Φ.U (HL (h2D hD q) A)) (blockOf y : Set (Site (SequenceAverages.N0 S))) ≤
      4 * (2 + 2 * (776 * max C 3 * S.L + 3)) * M := by
  have hM0 : 0 ≤ M := (field_nonneg Φ.U β A y).trans hMy
  refine supSet_le_of _ _ (by positivity) fun x hx => (pi_norm_le_iff_of_nonneg (by positivity)).2 fun _ => ?_
  show ‖∑ μ, Dbw (PairConcrete.aC S) Φ.U μ (hmul (h2D hD q) (A μ)) x‖ ≤ _
  calc ‖∑ μ, Dbw (PairConcrete.aC S) Φ.U μ (hmul (h2D hD q) (A μ)) x‖
      ≤ ∑ μ : Fin 4, ‖Dbw (PairConcrete.aC S) Φ.U μ (hmul (h2D hD q) (A μ)) x‖ := norm_sum_le _ _
    _ ≤ ∑ _μ : Fin 4, (2 + 2 * (776 * max C 3 * S.L + 3)) * M :=
        Finset.sum_le_sum fun μ _ => Dsh2_le_of hD hq hC0 hC hc hΦ β A y (Finset.mem_coe.1 hx) μ hMy hMn
    _ = 4 * (2 + 2 * (776 * max C 3 * S.L + 3)) * M := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; push_cast; ring

/-- **(W1), vanishing**: the source norm of `D^*_𝐔h²_□A` vanishes at the points outside `□̃⁴`, since `h_□` vanishes at the
sites of their blocks and at the backward neighbours of these. -/
lemma Dsfac_van (hq : (toDomainsDirichlet S hM hR hD).InD q) (U : Config N (SequenceAverages.N0 S))
    (A : Form1 N (SequenceAverages.N0 S)) (y : WalkLocal.Bp S) (hy : y.1 ∉ enl q 4) :
    supSet (fun _ : Unit => Ds1L (PairConcrete.aC S) U (HL (h2D hD q) A))
      (blockOf y : Set (Site (SequenceAverages.N0 S))) = 0 := by
  refine le_antisymm (supSet_le_of _ _ le_rfl fun x hx => ?_) (supSet_nonneg _ _)
  have hz : Ds1L (PairConcrete.aC S) U (HL (h2D hD q) A) x = 0 := by
    show ∑ μ, Dbw (PairConcrete.aC S) U μ (hmul (h2D hD q) (A μ)) x = 0
    refine Finset.sum_eq_zero fun μ _ => ?_
    have h1 := hWDir_zero_blk_far_sub hD hq y hy (Finset.mem_coe.1 hx) μ
    have h2 := (hWDir_zero_blk_far hD hq y hy (Finset.mem_coe.1 hx) μ).1
    rw [Dbw_hmul]
    simp [h2D, h1, h2]
  simp [hz]

/-- **(W1), reading**: `D^*_𝐔h²_□A` depends on `A` on `□̃⁴` only. -/
lemma Dsfac_reads (U : Config N (SequenceAverages.N0 S)) (A : Form1 N (SequenceAverages.N0 S)) :
    Ds1L (PairConcrete.aC S) U (HL (h2D hD q) A) =
      Ds1L (PairConcrete.aC S) U (HL (h2D hD q) (fun μ x => if x ∈ enl q 4 then A μ x else 0)) := by
  congr 1
  funext μ x
  show (((h2D hD q x : ℝ)) : ℂ) • A μ x = (((h2D hD q x : ℝ)) : ℂ) • (if x ∈ enl q 4 then A μ x else 0)
  split_ifs with hx
  · rfl
  · simp [h2D, hWDir_zero_of_not_mem hD hx]

/-- **(W2), locality**: `D^*_𝐔h²_□` depends on the configuration on the bonds of `□̃⁹` only: the term of the backward bond
`(x - e_μ, x)` vanishes unless `h_□(x - e_μ) ≠ 0`, and then both ends lie in `□̃⁹`. -/
lemma Dsfac_loc (U U' : Config N (SequenceAverages.N0 S))
    (hUU : ∀ μ x, x ∈ enl q 9 → x + unit _ μ ∈ enl q 9 → U μ x = U' μ x) :
    Ds1L (PairConcrete.aC S) U ∘ₗ HL (h2D hD q) = Ds1L (PairConcrete.aC S) U' ∘ₗ HL (h2D hD q) := by
  refine LinearMap.ext fun A => ?_
  funext x
  show ∑ μ, Dbw (PairConcrete.aC S) U μ (hmul (h2D hD q) (A μ)) x =
    ∑ μ, Dbw (PairConcrete.aC S) U' μ (hmul (h2D hD q) (A μ)) x
  refine Finset.sum_congr rfl fun μ _ => ?_
  show (PairConcrete.aC S)⁻¹ • (Ad (U μ (x - unit _ μ))⁻¹ (hmul (h2D hD q) (A μ) (x - unit _ μ)) -
      hmul (h2D hD q) (A μ) x) = (PairConcrete.aC S)⁻¹ • (Ad (U' μ (x - unit _ μ))⁻¹
        (hmul (h2D hD q) (A μ) (x - unit _ μ)) - hmul (h2D hD q) (A μ) x)
  by_cases hz : hWDir S hM hR hD q (x - unit _ μ) = 0
  · have e : hmul (h2D hD q) (A μ) (x - unit _ μ) = 0 := by simp [hmul, h2D, hz]
    rw [e]; simp [Ad]
  · have hs := sM_pos (S := S) q.1
    have h12 := a0_le_sM (S := S) q.1 hM
    have h1 := dist_lt_of_hW_ne hM hR (q := q) (dir_cutoff_ne_zero hM hR hD hz)
    have hz9 : x - unit _ μ ∈ enl q 9 := by
      show dist (S.ef (x - unit _ μ)) (cubeC hM hR (q := q)) ≤ (((9 : ℕ) : ℝ) + 1) * sM S q.1
      push_cast; linarith
    have hz9' : x - unit _ μ + unit _ μ ∈ enl q 9 := by
      have h2 := dist_ef_add_unit (x - unit _ μ) μ
      have h3 := dist_triangle (S.ef (x - unit _ μ + unit _ μ)) (S.ef (x - unit _ μ)) (cubeC hM hR (q := q))
      show dist (S.ef (x - unit _ μ + unit _ μ)) (cubeC hM hR (q := q)) ≤ (((9 : ℕ) : ℝ) + 1) * sM S q.1
      push_cast; linarith
    rw [hUU μ _ hz9 hz9']

/-- **(W2), covariance**: `D^*_{𝐔^u}h²_□(Ad_uA) = Ad_u D^*_𝐔h²_□A`. -/
lemma Dsfac_cov (U : Config N (SequenceAverages.N0 S)) (u : Site (SequenceAverages.N0 S) → GLN)
    (A : Form1 N (SequenceAverages.N0 S)) :
    Ds1L (PairConcrete.aC S) (U.gauge u) (HL (h2D hD q) (fun μ x => Ad (u x) (A μ x))) =
      fun x => Ad (u x) (Ds1L (PairConcrete.aC S) U (HL (h2D hD q) A) x) := by
  have e : HL (h2D hD q) (fun μ x => Ad (u x) (A μ x)) = fun μ x => Ad (u x) (HL (h2D hD q) A μ x) := by
    funext μ x
    show (((h2D hD q x : ℝ)) : ℂ) • Ad (u x) (A μ x) = Ad (u x) ((((h2D hD q x : ℝ)) : ℂ) • A μ x)
    rw [Ad_smul]
  rw [e]
  exact Ds1_gauge (PairConcrete.aC S) U u (HL (h2D hD q) A)

/-- `Ad` at the backward bond of a moved configuration: `U⁻¹e^{-iB}Ye^{iB}U`. -/
lemma Ad_moveC_inv_eq (U : Config N (SequenceAverages.N0 S)) (B : Form1 N (SequenceAverages.N0 S)) (μ : Fin 4)
    (x : Site (SequenceAverages.N0 S)) (Y : Mat) :
    Ad (AverageHolo.moveC U B μ x)⁻¹ Y = (((U μ x)⁻¹ : GLN) : Mat) * (NormedSpace.exp (-(Complex.I • B μ x)) * Y *
      NormedSpace.exp (Complex.I • B μ x)) * ((U μ x : GLN) : Mat) := by
  show (((expU (Complex.I • B μ x) * U μ x)⁻¹ : GLN) : Mat) * Y *
    ((((expU (Complex.I • B μ x) * U μ x)⁻¹)⁻¹ : GLN) : Mat) = _
  rw [inv_inv, mul_inv_rev, Units.val_mul, Units.val_mul, expU_val, expU_inv_val]
  noncomm_ring

/-- **(W2), holomorphy**: `v ↦ D^*_{𝐔(v)}h²_□`, `𝐔(v) = e^{ia₀v₁}U`, is holomorphic. -/
lemma Dsfac_holo (U : Config N (SequenceAverages.N0 S))
    (v : Form1 N (SequenceAverages.N0 S) × Form2 N (SequenceAverages.N0 S) × Form0 N (SequenceAverages.N0 S) ×
      Form1 N (SequenceAverages.N0 S)) :
    AnalyticAt ℂ (fun v' => LinearMap.toContinuousLinearMap
      (Ds1L (PairConcrete.aC S) (Quad.move U v').U ∘ₗ HL (h2D hD q))) v := by
  refine WalkLocal.triple_linear_family_analyticAt fun A => ?_
  refine AnalyticAt.pi fun x => ?_
  have hlin : ∀ (μ : Fin 4) (z : Site (SequenceAverages.N0 S)), AnalyticAt ℂ (fun v' : Form1 N (SequenceAverages.N0 S) ×
      Form2 N (SequenceAverages.N0 S) × Form0 N (SequenceAverages.N0 S) × Form1 N (SequenceAverages.N0 S) =>
        Complex.I • ((((SequenceAverages.a0 S : ℝ) : ℂ) • v'.1) μ z)) v := fun μ z => by
    have h0 : AnalyticAt ℂ (fun v' : Form1 N (SequenceAverages.N0 S) × Form2 N (SequenceAverages.N0 S) ×
        Form0 N (SequenceAverages.N0 S) × Form1 N (SequenceAverages.N0 S) => v'.1 μ z) v :=
      ((ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Site (SequenceAverages.N0 S) => Mat) z).comp
        ((ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin 4 => Site (SequenceAverages.N0 S) → Mat) μ).comp
          (ContinuousLinearMap.fst ℂ _ _))).analyticAt v
    exact (h0.const_smul (c := ((SequenceAverages.a0 S : ℝ) : ℂ))).const_smul (c := Complex.I)
  have e : ∀ v' : Form1 N (SequenceAverages.N0 S) × Form2 N (SequenceAverages.N0 S) ×
      Form0 N (SequenceAverages.N0 S) × Form1 N (SequenceAverages.N0 S),
      (Ds1L (PairConcrete.aC S) (Quad.move U v').U ∘ₗ HL (h2D hD q)) A x =
        ∑ μ, (PairConcrete.aC S)⁻¹ • ((((U μ (x - unit _ μ))⁻¹ : GLN) : Mat) *
          (NormedSpace.exp (-(Complex.I • ((((SequenceAverages.a0 S : ℝ) : ℂ) • v'.1) μ (x - unit _ μ)))) *
            hmul (h2D hD q) (A μ) (x - unit _ μ) *
            NormedSpace.exp (Complex.I • ((((SequenceAverages.a0 S : ℝ) : ℂ) • v'.1) μ (x - unit _ μ)))) *
          ((U μ (x - unit _ μ) : GLN) : Mat) - hmul (h2D hD q) (A μ) x) := fun v' => by
    show ∑ μ, Dbw (PairConcrete.aC S) (AverageHolo.moveC U (((SequenceAverages.a0 S : ℝ) : ℂ) • v'.1)) μ
      (hmul (h2D hD q) (A μ)) x = _
    refine Finset.sum_congr rfl fun μ _ => ?_
    show (PairConcrete.aC S)⁻¹ • (Ad (AverageHolo.moveC U (((SequenceAverages.a0 S : ℝ) : ℂ) • v'.1) μ
      (x - unit _ μ))⁻¹ (hmul (h2D hD q) (A μ) (x - unit _ μ)) - hmul (h2D hD q) (A μ) x) = _
    rw [Ad_moveC_inv_eq]
  simp only [e]
  refine Finset.analyticAt_fun_sum _ fun μ _ => ?_
  have hm := (NormedSpace.exp_analytic _).comp (hlin μ (x - unit _ μ)).neg
  have hp := (NormedSpace.exp_analytic _).comp (hlin μ (x - unit _ μ))
  exact ((((analyticAt_const.mul ((hm.mul analyticAt_const).mul hp)).mul analyticAt_const).sub
    analyticAt_const).const_smul (c := (PairConcrete.aC S)⁻¹))

end DsFactor

/-- **The family `D^*_𝐔h²_□`** (`lem:local-units`(ii), second factor): with the walks `(□)`, on `𝔔_u` with
`c_cube ≤ 1/4`, a family of walk terms from fields to sources with the constants `(e^{δD₀}·4(2 + 2K), 0, δ)` for every
`δ ≥ 0`, `D₀ = 4L(L + 2)`, `K = 776max(C,3)L + 3` (uniform in `M_w`). -/
theorem Dsfac_family (hD : GridDirichlet S hM hR ΩD) (RW : ℕ) {G : GaugeGroup N} {ccube : ℝ} (hc : ccube ≤ 1 / 4)
    (β : ℝ) {C : ℝ} (hC0 : 0 ≤ C) (hC : ∀ x y, |prof x - prof y| ≤ C * |x - y|) {δ : ℝ} (hδ : 0 ≤ δ)
    (ω : {q : Cube S hM hR // (toDomainsDirichlet S hM hR hD).InD q} → RWalk hD RW)
    (hω : ∀ q, (ω q).cubes = [(q.1, 0)]) :
    IsWalkFamily G (fieldKind1 β) sourceKind (Qu (hM := hM) (hR := hR) G ccube)
      (Real.exp (δ * (4 * S.L * (S.L + 2))) * (4 * (2 + 2 * (776 * max C 3 * S.L + 3)))) 0 δ ω
      (fun _ => Real.exp (δ * (4 * S.L * (S.L + 2))) * (4 * (2 + 2 * (776 * max C 3 * S.L + 3))))
      (fun q Φ => LinearMap.toContinuousLinearMap (Ds1L (PairConcrete.aC S) Φ.U ∘ₗ HL (h2D hD q.1))) := by
  have hK : 0 ≤ 4 * (2 + 2 * (776 * max C 3 * S.L + 3)) := by positivity
  refine oneCube_family_near (fieldKind1 β) sourceKind _ Subtype.val Subtype.val_injective ω hω _ hK 0 hδ
    (fun U f y => field_nonneg U β _ y) (fun q Φ _ f => ?_) (fun q Φ _ f y hy => ?_)
    (fun q Φ hΦ f y hy M hM => ?_) (fun q Φ Φ' hEq => ?_) (fun q U v _ => Dsfac_holo hD q.1 U v)
    (fun q Φ u _ _ _ f => ?_)
  · exact Dsfac_reads hD q.1 Φ.U f
  · exact Dsfac_van hD q.1 q.2 Φ.U f y hy
  · have hQ : Φ ∈ QSmall G ccube 9 q.1 := by
      have h := hΦ q.1 0 q.2 (Nat.zero_le _) subset_rfl
      unfold Qu at h
      rw [if_pos rfl] at h
      exact h
    have hy9 : y.1 ∈ enl q.1 9 := by
      have : y.1 ∈ enl q.1 4 := hy
      unfold enl tcube at this ⊢
      have hs := sM_pos (S := S) q.1.1
      simp only [Set.mem_setOf_eq] at this ⊢
      push_cast at this ⊢
      linarith
    rw [zpow_zero, mul_one]
    exact Dsfac_bound hD q.1 q.2 hC0 hC hc hQ β f y
      (hM y hy ((dist_single_self (hω q) hy9).trans (by positivity)))
      fun y' hy' hd => hM y' hy' ((dist_single_le (hω q) hy9 y'.1).trans hd)
  · show LinearMap.toContinuousLinearMap (Ds1L (PairConcrete.aC S) Φ.U ∘ₗ HL (h2D hD q.1)) =
      LinearMap.toContinuousLinearMap (Ds1L (PairConcrete.aC S) Φ'.U ∘ₗ HL (h2D hD q.1))
    rw [Dsfac_loc hD q.1 Φ.U Φ'.U fun μ x hx hx' => (hEq.2.1 μ x hx hx').1]
  · exact Dsfac_cov hD q.1 Φ.U u f

end WalkFamilies
end CoreLean

end
