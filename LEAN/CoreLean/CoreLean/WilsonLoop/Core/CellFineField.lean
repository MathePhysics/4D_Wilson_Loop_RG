module

public import CoreLean.WilsonLoop.Core.CellTermsSum
public import CoreLean.WilsonLoop.Core.DomainSum
public import CoreLean.WilsonLoop.Core.LandauOperatorsOne
public import CoreLean.WilsonLoop.Core.ResponseDecay
public import CoreLean.WilsonLoop.Core.TermSecondForm

/-!
# The form of a cell at a field of the fine lattice

Core (`BALABAN_CORE.tex`), the proof of `lem:cell-energy`, "The fine field": let `A` be a field on the fine lattice with values in `𝔤` such that `∂^*∂A` vanishes at the points of a distance of less than `D₀a_j` from the cell `□`, and `B = a_jQ_j(1)A` its averages. Then the sum of the second derivatives of the terms of the cell at `A` differs from the form of the cell at `B` by at most `C E₀ρ₀^{-2} M⁴ e^{-θ'D₀} a_j³‖∂^*∂A‖_∞ (a + a_j³‖∂^*∂A‖_∞)`, `a` a bound of the norms `‖A‖_X`.

For a single term this is `HasFieldBounds.norm_secondForm_sub_nearTerm_le` with the decay of the response (`exists_xNormF_landauResponse_le`). A domain `X` which meets the cell comes closer to the support of the source by at most `M a_j(d_j(X) + 2)`, and the factor `e^{-κd_j(X)}` of the term pays for this if the rate is at most `1/M`.

* `sum_cellTerms_exp_le`: the sum over the terms of a cell.
* `exists_norm_sum_secondForm_sub_cellSecondForm_le`: the form of a cell at a field.
-/

@[expose] public section

open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean.WilsonLoop

open Finset Lattices SeqDom SequenceAverages SequenceIndex SequenceOperators RetainedSmallField RetainedGauge PairConcrete GaugeGroup

/-- **The sum over the domains through the points of a cell**: `∑ e^{-κd(X)} ≤ M⁴ c_dom` for a set of pairs of a point `z` of the cell and a domain `X ∋ z`, where `M⁴` is the number of the points in the cell. -/
theorem sum_cellPairs_exp_le {C : CubeSystem} {n : ℕ} (hn : n ≤ C.k) {κ : ℝ} (hκ : kappaC ≤ κ) {b : (C.pi n hn).Idx} {T : Finset ((C.cells n hn).Idx × Finset (C.pi n hn).Idx)}
    (hT : ∀ p ∈ T, p.2 ∈ Cubes.domains (C.pi n hn).num ∧ p.1 ∈ (C.cells n hn).pointsIn ((C.pi n hn).unionSites p.2) ∧ p.1 ∈ (C.cells n hn).pointsIn ((C.pi n hn).sites b)) :
    ∑ p ∈ T, Real.exp (-(κ * (C.pi n hn).linSize p.2)) ≤ (C.M : ℝ) ^ 4 * PolymerGrid.D7 := by
  classical
  have hb : ∀ p ∈ T, p ∈ (C.cells n hn).pointsIn ((C.pi n hn).sites b) ×ˢ (Cubes.domains (C.pi n hn).num).filter fun X ↦ b ∈ X := fun p hp ↦ by
    obtain ⟨h1, h2, h3⟩ := hT p hp
    refine mem_product.2 ⟨h3, mem_filter.2 ⟨h1, ?_⟩⟩
    have h4 := CubeGrid.mem_unionSites.1 (CubeGrid.mem_pointsIn.1 h2)
    rwa [CubeGrid.mem_sites.1 (CubeGrid.mem_pointsIn.1 h3)] at h4
  have hs : (C.pi n hn).sites b = (C.pi n hn).unionSites {b} := by
    ext x
    rw [CubeGrid.mem_sites, CubeGrid.mem_unionSites, mem_singleton]
  have hc : #((C.cells n hn).pointsIn ((C.pi n hn).sites b)) = C.M ^ 4 := by
    rw [hs, CubeGrid.card_pointsIn_unionSites (CubeSystem.cells_side_dvd_pi hn), card_singleton, one_mul, C.pi_side, C.cells_side, Nat.mul_div_cancel _ (pow_pos C.L_pos n)]
  calc ∑ p ∈ T, Real.exp (-(κ * (C.pi n hn).linSize p.2))
      ≤ ∑ p ∈ (C.cells n hn).pointsIn ((C.pi n hn).sites b) ×ˢ (Cubes.domains (C.pi n hn).num).filter (fun X ↦ b ∈ X), Real.exp (-(κ * (C.pi n hn).linSize p.2)) := sum_le_sum_of_subset_of_nonneg hb fun _ _ _ ↦ (Real.exp_pos _).le
    _ = (C.M : ℝ) ^ 4 * ∑ X ∈ (Cubes.domains (C.pi n hn).num).filter (fun X ↦ b ∈ X), Real.exp (-(κ * (C.pi n hn).linSize X)) := by
      rw [sum_product]
      simp only [sum_const, hc, nsmul_eq_mul, Nat.cast_pow]
    _ ≤ (C.M : ℝ) ^ 4 * PolymerGrid.D7 := mul_le_mul_of_nonneg_left (CubeGrid.sum_exp_neg_linSize_le_D7 _ hκ b) (by positivity)

/-- **The sum over the terms of a cell**: `∑ e^{-κd(X)} ≤ M⁴ c_dom`. -/
theorem sum_cellTerms_exp_le {C : CubeSystem} {n : ℕ} (hn : n ≤ C.k) {κ : ℝ} (hκ : kappaC ≤ κ) (b : (C.pi n hn).Idx) (ρ : ℕ) :
    ∑ p ∈ (C.pi n hn).cellTerms (C.cells n hn) b ρ, Real.exp (-(κ * (C.pi n hn).linSize p.2)) ≤ (C.M : ℝ) ^ 4 * PolymerGrid.D7 :=
  sum_cellPairs_exp_le hn hκ fun p hp ↦ by
    obtain ⟨h1, h2, h3, -, -⟩ := CubeGrid.mem_cellTerms.1 hp
    exact ⟨h1, h2, h3⟩

variable {N : ℕ} [NeZero N] {G : GaugeGroup N}

/-- **The operators of the zone sequence of the full torus**: the sequence is that with the block size `L^{m_c}`, regarded with a smaller block size, and the operators do not depend on the block size. So the conclusion of `thm:landau-operators` and the decay of the response hold if `L^{m_c}` is beyond a threshold. -/
theorem exists_xNormF_landauResponse_zoneT_le [CompactSpace G.carrier] [ConnectedSpace G.carrier] (hG₀ : G.LieInput) (L : ℕ) :
    ∃ (K : LandauOperatorsConstants) (Mc : ℕ) (θ : ℝ), 0 < θ ∧
      (∀ {hG : G.LieInput} {S : SeqDom} (Q : PairSetting hG S) {j : ℕ} (hj : j ≤ S.k), S.L = L → Mc ≤ S.L ^ Q.mc → K.HoldsAt hG (zoneT S Q Set.univ j hj) RelativeAverage.oneC 0) ∧
      ∀ {β : ℝ}, 0 < β → β < 1 → ∃ C : ℝ, 0 < C ∧ ∀ {hG : G.LieInput} {S : SeqDom} (Q : PairSetting hG S) {j : ℕ} (hj : j ≤ S.k), S.L = L → Mc ≤ S.L ^ Q.mc →
        ∀ (X : Set (Tor (ellT S.L S.mT))), (∃ x, S.ef x ∈ X) → ∀ (f : Form1 N (SequenceAverages.N0 S)) (M D : ℝ), 0 ≤ M → (∀ μ x, ‖f μ x‖ ≤ M) →
          (∀ μ x, f μ x ≠ 0 → ∀ x', S.ef x' ∈ X → D ≤ (Blocks.dinf x' x : ℝ) / (S.L : ℝ) ^ j) →
            xNormF S X j β (landauResponse hG (zoneT S Q Set.univ j hj) f) ≤ C * Real.exp (-(θ * D)) * (sp S.L S.k j ^ 3 * M) := by
  obtain ⟨Mc₁, θ, hθ, hdec⟩ := exists_xNormF_landauResponse_le hG₀ L
  obtain ⟨K, Mc₂, -, hK⟩ := exists_holdsAt_one hG₀ L
  refine ⟨K, max Mc₁ Mc₂, θ, hθ, fun {hG} {S} Q {j} hj hL hMc ↦ ?_, fun {β} hβ hβ1 ↦ ?_⟩
  · obtain rfl : hG = hG₀ := rfl
    exact (K.holdsAt_retainedBaseReblock_iff hG _ Q.m₁_le _ _ 0).2 (hK (derivedSeq S hG Q.P Q.mc j hj Q.mc_le Set.univ) hL ((le_max_right _ _).trans hMc))
  · obtain ⟨C, hC, h⟩ := hdec hβ hβ1
    refine ⟨C, hC, fun {hG} {S} Q {j} hj hL hMc X hX f M D hM hf hD ↦ ?_⟩
    obtain rfl : hG = hG₀ := rfl
    rw [show landauResponse hG (zoneT S Q Set.univ j hj) = landauResponse hG (derivedSeq S hG Q.P Q.mc j hj Q.mc_le Set.univ) from landauResponse_retainedBaseReblock hG _ Q.m₁_le _]
    exact h (derivedSeq S hG Q.P Q.mc j hj Q.mc_le Set.univ) hL ((le_max_left _ _).trans hMc) j ((zone_univ_Ω_eq (N := N) S Q hj j).trans (if_pos le_rfl)) (zone_Ω_succ (N := N) S Q Set.univ hj) X hX f M D hM hf hD

/-- **The form of a cell at a field of the fine lattice** (Core, the proof of `lem:cell-energy`, "The fine field"). The block size `L^{m_c}` of the minimal sequences is beyond a threshold and the rate is `min{θ, 1/M}`, both with numbers which depend on `L` and `G` only; the constant depends on `β_d` too. -/
theorem exists_norm_sum_secondForm_sub_cellSecondForm_le [CompactSpace G.carrier] [ConnectedSpace G.carrier] (hsimple : G.IsSimple) (hG : G.LieInput) (L : ℕ) :
    ∃ (Mc : ℕ) (θ : ℝ), 0 < θ ∧ ∀ {βd : ℝ}, 0 < βd → βd < 1 → ∃ C₁ : ℝ, 0 < C₁ ∧ ∀ {C : CubeSystem} {P : PairSpaceParams N C G} {n : ℕ} {hn : n + 1 ≤ C.k}, C.L = L → Mc ≤ C.L ^ P.setting.pair.mc → P.setting.pair.βd = βd → 0 < P.setting.pair.P.aV0 →
      ∀ (c : ZoneChart C.seqDom P.setting.pair Set.univ (n + 1) hn) (E : RegularFamily N (C.pi (n + 1) hn) (C.cells (n + 1) hn)) {ρ₀ E₀ κ : ℝ}, HasFieldBounds P.setting.pair hn E.toTermFamily ρ₀ E₀ κ → 0 < ρ₀ → 0 ≤ E₀ → kappaC + 1 ≤ κ →
      ∀ (ρ : ℕ) (b : (C.pi (n + 1) hn).Idx) {A : Form1 N (SequenceAverages.N0 C.seqDom)}, (∀ μ x, A μ x ∈ G.lie) → ∀ {B : LBond (zoneT C.seqDom P.setting.pair Set.univ (n + 1) hn) → G.lieCSubmodule P.setting.hG},
        (∀ cb, RemainderLink.Lseq (zoneT C.seqDom P.setting.pair Set.univ (n + 1) hn) (fun _ ↦ True) (fun W ↦ LogM (W : Matrix (Fin N) (Fin N) ℂ)) RelativeAverage.oneC cb A = (B cb : Matrix (Fin N) (Fin N) ℂ)) →
      ∀ {f : Form1 N (SequenceAverages.N0 C.seqDom)}, f = hessLin (aC C.seqDom) P.setting.hG (aC_ne C.seqDom) RelativeAverage.oneC A → ∀ {a M D₀ : ℝ}, 0 ≤ a → 0 ≤ M → (∀ μ x, ‖f μ x‖ ≤ M) →
        (∀ μ x, f μ x ≠ 0 → ∀ z ∈ (C.cells (n + 1) hn).pointsIn ((C.pi (n + 1) hn).sites b), D₀ * sp C.seqDom.L C.seqDom.k (n + 1) ≤ dist (C.emb ((C.cells (n + 1) hn).centre z)) (C.seqDom.ef x)) →
        (∀ p ∈ (C.pi (n + 1) hn).cellTerms (C.cells (n + 1) hn) b ρ, xNormF C.seqDom (C.toTorus ((C.pi (n + 1) hn).unionSites p.2)) (n + 1) βd A ≤ a) →
        ‖∑ p ∈ (C.pi (n + 1) hn).cellTerms (C.cells (n + 1) hn) b ρ, iteratedFDeriv ℂ 2 (fieldTerm P.setting.hG E.toTermFamily (C.toTorus ((C.pi (n + 1) hn).unionSites p.2)) (C.emb ((C.cells (n + 1) hn).centre p.1))) 0 ![formProjL C.seqDom P.setting.hG A, formProjL C.seqDom P.setting.hG A] - cellSecondForm c E ρ b B B‖ ≤
          C₁ * (E₀ / ρ₀ ^ 2) * (C.M : ℝ) ^ 4 * Real.exp (-(min θ (C.M : ℝ)⁻¹ * D₀)) * (sp C.seqDom.L C.seqDom.k (n + 1) ^ 3 * M * (a + sp C.seqDom.L C.seqDom.k (n + 1) ^ 3 * M)) := by
  classical
  obtain ⟨K, Mc, θ, hθ, hK, hdec⟩ := exists_xNormF_landauResponse_zoneT_le hG L
  refine ⟨Mc, θ, hθ, fun {βd} hβ hβ1 ↦ ?_⟩
  obtain ⟨Cr, hCr, hdec⟩ := hdec hβ hβ1
  refine ⟨144 * Cr * (2 + Cr) * Real.exp 2 * PolymerGrid.D7, mul_pos (by positivity) PolymerGrid.D7_pos, ?_⟩
  intro C P n hn hL hMc hβd haV c E ρ₀ E₀ κ h hρ₀ hE₀ hκ ρ b A hA B hB f hfA a M D₀ ha hM hf hsupp hAa
  obtain ⟨r, hr⟩ : ∃ r, r = sp C.seqDom.L C.seqDom.k (n + 1) ^ 3 * M := ⟨_, rfl⟩
  obtain ⟨θ', hθ'⟩ : ∃ θ', θ' = min θ (C.M : ℝ)⁻¹ := ⟨_, rfl⟩
  have hsp : 0 < sp C.seqDom.L C.seqDom.k (n + 1) := Lattices.sp_pos C.seqDom.Lpos _
  have hr0 : 0 ≤ r := by rw [hr]; positivity
  have hM1 : (0 : ℝ) < C.M := by exact_mod_cast pow_pos C.L_pos C.eM
  have hθ0 : 0 < θ' := by rw [hθ']; exact lt_min hθ (inv_pos.2 hM1)
  have hθM : θ' * C.M ≤ 1 := by
    rw [hθ']
    exact (mul_le_mul_of_nonneg_right (min_le_right _ _) hM1.le).trans_eq (inv_mul_cancel₀ hM1.ne')
  rw [← hr, ← hθ', cellSecondForm, ← sum_sub_distrib]
  -- the bound of a single term
  have hterm : ∀ p ∈ (C.pi (n + 1) hn).cellTerms (C.cells (n + 1) hn) b ρ,
      ‖iteratedFDeriv ℂ 2 (fieldTerm P.setting.hG E.toTermFamily (C.toTorus ((C.pi (n + 1) hn).unionSites p.2)) (C.emb ((C.cells (n + 1) hn).centre p.1))) 0 ![formProjL C.seqDom P.setting.hG A, formProjL C.seqDom P.setting.hG A] - iteratedFDeriv ℂ 2 (nearTerm c E.toTermFamily (C.toTorus ((C.pi (n + 1) hn).unionSites p.2)) (C.emb ((C.cells (n + 1) hn).centre p.1))) 0 ![B, B]‖ ≤
        144 * Cr * (2 + Cr) * Real.exp 2 * (E₀ / ρ₀ ^ 2) * Real.exp (-(θ' * D₀)) * (r * (a + r)) * Real.exp (-((κ - 1) * (C.pi (n + 1) hn).linSize p.2)) := fun p hp ↦ by
    obtain ⟨hdom, hz, hzb, -, -⟩ := CubeGrid.mem_cellTerms.1 hp
    obtain ⟨y, hy⟩ := levelCell_bijective (C := C) (hn := hn) |>.2 p.1
    have hyX : C.toTorus ((C.pi (n + 1) hn).unionSites p.2) ∈ polDomains C.seqDom hn (levelPoint C.seqDom (n + 1) y) :=
      pairDomains_subset (hn := hn) (T := {p}) (fun q hq ↦ by rw [mem_singleton.1 hq]; exact ⟨hdom, hz⟩) y (mem_image.2 ⟨p, mem_filter.2 ⟨mem_singleton_self _, hy.symm⟩, rfl⟩)
    have hzX : C.emb ((C.cells (n + 1) hn).centre p.1) ∈ C.toTorus ((C.pi (n + 1) hn).unionSites p.2) := Scales.emb_mem_toTorus.2 (CubeGrid.mem_pointsIn.1 hz)
    have hlin : linearSize C.seqDom (n + 1) (C.toTorus ((C.pi (n + 1) hn).unionSites p.2)) = (C.pi (n + 1) hn).linSize p.2 :=
      C.pairSeq.linearSize_toTorus_unionSites hn (Or.inr (Cubes.mem_domains.1 hdom))
    have hd0 := CubeGrid.linSize_nonneg (g := C.pi (n + 1) hn) p.2
    have hloc : IsLocDomain C.seqDom (n + 1) (C.toTorus ((C.pi (n + 1) hn).unionSites p.2)) := ((mem_polDomains C.seqDom hn _ _).1 hyX).1
    -- the response on the domain
    have hresp : ∀ D : ℝ, (∀ μ x, f μ x ≠ 0 → ∀ x', C.seqDom.ef x' ∈ C.toTorus ((C.pi (n + 1) hn).unionSites p.2) → D ≤ (Blocks.dinf x' x : ℝ) / (C.seqDom.L : ℝ) ^ (n + 1)) →
        xNormF C.seqDom (C.toTorus ((C.pi (n + 1) hn).unionSites p.2)) (n + 1) βd (landauResponse P.setting.hG (zoneT C.seqDom P.setting.pair Set.univ (n + 1) hn) f) ≤ Cr * Real.exp (-(θ * D)) * r := fun D hD ↦ by
      rw [hr]
      have hx : ∃ x : Site (SequenceAverages.N0 C.seqDom), C.seqDom.ef x ∈ C.toTorus ((C.pi (n + 1) hn).unionSites p.2) := by
        refine ⟨((C.cells (n + 1) hn).centre p.1).cast C.size_eq_N0, ?_⟩
        rw [show C.seqDom.ef (((C.cells (n + 1) hn).centre p.1).cast C.size_eq_N0) = C.emb ((((C.cells (n + 1) hn).centre p.1).cast C.size_eq_N0).cast C.size_eq_N0.symm) from C.pairSeq.ef_eq_emb _, Site.cast_symm_cast]
        exact hzX
      exact hdec P.setting.pair hn hL hMc _ hx f M D hM hf hD
    obtain ⟨R, hR⟩ : ∃ R, R = xNormF C.seqDom (C.toTorus ((C.pi (n + 1) hn).unionSites p.2)) (n + 1) βd (landauResponse P.setting.hG (zoneT C.seqDom P.setting.pair Set.univ (n + 1) hn) f) := ⟨_, rfl⟩
    rw [← hR] at hresp
    have hR0 : 0 ≤ R := by rw [hR]; exact xNormF_nonneg _ _ _ _ _
    have hR1 : R ≤ Cr * r := by
      refine (hresp 0 fun μ x _ x' _ ↦ by positivity).trans_eq ?_
      rw [mul_zero, neg_zero, Real.exp_zero, mul_one]
    have hR2 : R ≤ Cr * Real.exp (-(θ' * (D₀ - C.M * ((C.pi (n + 1) hn).linSize p.2 + 2)))) * r := by
      refine (hresp (max (D₀ - C.M * ((C.pi (n + 1) hn).linSize p.2 + 2)) 0) fun μ x hx x' hx' ↦ max_le ?_ (by positivity)).trans ?_
      · have h1 := hsupp μ x hx p.1 hzb
        have h2 := dist_le_linearSize C.seqDom hn hloc hzX hx'
        have h3 := dist_triangle (C.emb ((C.cells (n + 1) hn).centre p.1)) (C.seqDom.ef x') (C.seqDom.ef x)
        have h4 := WalkFamilies.dist_ef_eq (S := C.seqDom) x' x
        have h5 : gridSide C.seqDom (C.seqDom.L ^ C.seqDom.mM) (n + 1) = C.M * sp C.seqDom.L C.seqDom.k (n + 1) := by
          rw [gridSide, Nat.cast_pow]
          exact congrArg (· * sp C.seqDom.L C.seqDom.k (n + 1)) (Nat.cast_pow C.L C.eM).symm
        have h6 : sp C.seqDom.L C.seqDom.k (n + 1) = (C.seqDom.L : ℝ) ^ (n + 1) * a0 C.seqDom := rfl
        have hL0 : (0 : ℝ) < (C.seqDom.L : ℝ) ^ (n + 1) := pow_pos (by exact_mod_cast C.seqDom.Lpos) _
        rw [hlin, h5] at h2
        have h7 : (D₀ - C.M * ((C.pi (n + 1) hn).linSize p.2 + 2)) * sp C.seqDom.L C.seqDom.k (n + 1) ≤ (Blocks.dinf x' x : ℝ) / (C.seqDom.L : ℝ) ^ (n + 1) * sp C.seqDom.L C.seqDom.k (n + 1) := by
          have h8 : D₀ * sp C.seqDom.L C.seqDom.k (n + 1) - C.M * sp C.seqDom.L C.seqDom.k (n + 1) * ((C.pi (n + 1) hn).linSize p.2 + 2) ≤ dist (C.seqDom.ef x') (C.seqDom.ef x) :=
            sub_le_iff_le_add.2 (h1.trans (h3.trans ((add_le_add_left h2 _).trans_eq (add_comm _ _))))
          calc (D₀ - C.M * ((C.pi (n + 1) hn).linSize p.2 + 2)) * sp C.seqDom.L C.seqDom.k (n + 1) = D₀ * sp C.seqDom.L C.seqDom.k (n + 1) - C.M * sp C.seqDom.L C.seqDom.k (n + 1) * ((C.pi (n + 1) hn).linSize p.2 + 2) := by ring
            _ ≤ dist (C.seqDom.ef x') (C.seqDom.ef x) := h8
            _ = (Blocks.dinf x' x : ℝ) * a0 C.seqDom := h4
            _ = _ := by rw [h6]; field_simp
        exact le_of_mul_le_mul_right h7 hsp
      · refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 (neg_le_neg ?_)) hCr.le) hr0
        calc θ' * (D₀ - C.M * ((C.pi (n + 1) hn).linSize p.2 + 2)) ≤ θ' * max (D₀ - C.M * ((C.pi (n + 1) hn).linSize p.2 + 2)) 0 := mul_le_mul_of_nonneg_left (le_max_left _ _) hθ0.le
          _ ≤ θ * max (D₀ - C.M * ((C.pi (n + 1) hn).linSize p.2 + 2)) 0 := mul_le_mul_of_nonneg_right (by rw [hθ']; exact min_le_left _ _) (le_max_right _ _)
    -- the difference of the two second derivatives
    have hmain := h.norm_secondForm_sub_nearTerm_le hρ₀ hyX hsimple G.isClosed_mats G.isConnected_carrier (Nat.succ_pos n) haV c (hK P.setting.pair hn hL hMc) hA hB hfA
    rw [← emb_centre_levelCell (hn := hn) y, hy, hβd, ← hR, hlin] at hmain
    refine hmain.trans ?_
    have hAp := hAa p hp
    have hexp : Real.exp (-κ * (C.pi (n + 1) hn).linSize p.2) * Real.exp (-(θ' * (D₀ - C.M * ((C.pi (n + 1) hn).linSize p.2 + 2)))) ≤ Real.exp 2 * Real.exp (-(θ' * D₀)) * Real.exp (-((κ - 1) * (C.pi (n + 1) hn).linSize p.2)) := by
      rw [← Real.exp_add, ← Real.exp_add, ← Real.exp_add]
      refine Real.exp_le_exp.2 ?_
      have h1 := mul_le_mul_of_nonneg_right hθM (by linarith only [hd0] : 0 ≤ (C.pi (n + 1) hn).linSize p.2 + 2)
      linarith only [h1]
    have h2 : 2 * xNormF C.seqDom (C.toTorus ((C.pi (n + 1) hn).unionSites p.2)) (n + 1) βd A + R ≤ (2 + Cr) * (a + r) := by
      have h3 : 0 ≤ Cr * a := mul_nonneg hCr.le ha
      linarith only [hAp, hR1, h3, hr0]
    have h3 : R * (2 * xNormF C.seqDom (C.toTorus ((C.pi (n + 1) hn).unionSites p.2)) (n + 1) βd A + R) ≤ Cr * Real.exp (-(θ' * (D₀ - C.M * ((C.pi (n + 1) hn).linSize p.2 + 2)))) * r * ((2 + Cr) * (a + r)) :=
      mul_le_mul hR2 h2 (add_nonneg (mul_nonneg two_pos.le (xNormF_nonneg _ _ _ _ _)) hR0) (by positivity)
    calc E₀ * Real.exp (-κ * (C.pi (n + 1) hn).linSize p.2) * (12 / ρ₀) ^ 2 * (R * (2 * xNormF C.seqDom (C.toTorus ((C.pi (n + 1) hn).unionSites p.2)) (n + 1) βd A + R))
        ≤ E₀ * Real.exp (-κ * (C.pi (n + 1) hn).linSize p.2) * (12 / ρ₀) ^ 2 * (Cr * Real.exp (-(θ' * (D₀ - C.M * ((C.pi (n + 1) hn).linSize p.2 + 2)))) * r * ((2 + Cr) * (a + r))) := mul_le_mul_of_nonneg_left h3 (by positivity)
      _ = 144 * Cr * (2 + Cr) * (E₀ / ρ₀ ^ 2) * (r * (a + r)) * (Real.exp (-κ * (C.pi (n + 1) hn).linSize p.2) * Real.exp (-(θ' * (D₀ - C.M * ((C.pi (n + 1) hn).linSize p.2 + 2))))) := by ring
      _ ≤ 144 * Cr * (2 + Cr) * (E₀ / ρ₀ ^ 2) * (r * (a + r)) * (Real.exp 2 * Real.exp (-(θ' * D₀)) * Real.exp (-((κ - 1) * (C.pi (n + 1) hn).linSize p.2))) := mul_le_mul_of_nonneg_left hexp (by positivity)
      _ = _ := by ring
  refine (norm_sum_le _ _).trans ((sum_le_sum hterm).trans ?_)
  rw [← mul_sum]
  have h1 := sum_cellTerms_exp_le hn (κ := κ - 1) (by linarith only [hκ]) b ρ
  have h0 : 0 ≤ 144 * Cr * (2 + Cr) * Real.exp 2 * (E₀ / ρ₀ ^ 2) * Real.exp (-(θ' * D₀)) * (r * (a + r)) := by positivity
  refine (mul_le_mul_of_nonneg_left h1 h0).trans_eq ?_
  ring

end CoreLean.WilsonLoop

end
