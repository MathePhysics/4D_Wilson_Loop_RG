module

public import CoreLean.UnitFormAhat
public import CoreLean.UnitFormLocal
public import CoreLean.UnitLatticeIIIPos
public import CoreLean.RetainedUnitFormTrivialReblock

@[expose] public section

/-! # `lem:unit-inverse-walks`, (UI3a): the quadratic form of `Γ_S(𝐔, 0)`

`def:unit-walks`(iii): `Σ_{b ∈ S}tr B̃(b)(Γ_SB̃')(b) = ⟨CB̃, Δ^{(n)}CB̃'⟩`. Here, on the data of the layer `n`, at a setting
of the step with `c' = 𝖼(𝒪)` and `𝖻^*(𝒪) ⊆ b'^*`, for `S ⊆ 𝖻^*(𝒪)` and `μ` with values in `𝔤^c`:

`Σ_c ntr(μ(c)(Γ_S(𝐔, 0)ν)(c)) = ⟨CR_Sμ, Δ^{(n)}CR_Sν⟩ = unitBil(CR_Sμ, CR_Sν)` (`gammaS_zero_pair`),

from `Γ_S(𝐔, 0) = 1_SπĈᵀÂĈ1_S` (`gammaS_zero_dat`): `1_S` is symmetric for the pairing (`wpair_restrS`), `π` drops
against the `𝔤^c`-valued `μ` (`wpair_projD`), `Ĉᵀ` is the transpose of `Ĉ` (`chatT_spec`), and `Â = liftF𝔄R_{𝖻(𝒪)}` with
`⟨B, 𝔄B'⟩ = unitBil(B, B')` at `𝐉 = 0` (`unitBil_zero_eq`, `pF_eq_wpair`). -/

open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean
namespace WalkFamilies

open Lattices SeqDom SequenceAverages SequenceIndex WalkLocal SFBounds BlockFormDirichlet WalkBridge PartitionUnity
  SequenceOperators CompressedInverse RetainedUnit ConcretePairing MultiscaleAverages RetainedGauge

open scoped Classical

variable {N : ℕ} [NeZero N] {G : GaugeGroup N} (hG : G.LieInput)

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ

variable {S : SeqDom} {n : ℕ}

local notation "Dat" => (LBond (oldSeq S n) → Mat)
local notation "Bd" => Fin 4 × Site (nn (hS S) S.mT S.k n)

omit [NeZero N] in
/-- `1_S` is symmetric for `Σ_c ntr(μ(c)ν(c))`. -/
lemma wpair_restrS (Sb : Set Bd) (μ X : Dat) :
    wpair (fun _ : LBond (oldSeq S n) => (1 : ℂ)) μ (restrS S n Sb X) =
      wpair (fun _ : LBond (oldSeq S n) => (1 : ℂ)) (restrS S n Sb μ) X := by
  simp only [wpair_apply, one_mul]
  refine Finset.sum_congr rfl fun c _ => ?_
  rw [restrS_apply, restrS_apply]
  split_ifs <;> simp [ntr]

/-- `π` drops against a `𝔤^c`-valued function: `Σ_c ntr(μ(c)(πX)(c)) = Σ_c ntr(μ(c)X(c))`. -/
lemma wpair_projD {μ : Dat} (hμ : ∀ c, μ c ∈ G.lieC) (X : Dat) :
    wpair (fun _ : LBond (oldSeq S n) => (1 : ℂ)) μ (projD hG (oldSeq S n) X) =
      wpair (fun _ : LBond (oldSeq S n) => (1 : ℂ)) μ X := by
  simp only [wpair_apply, one_mul]
  refine Finset.sum_congr rfl fun c _ => ?_
  rw [projD_apply]
  have hperp : piProj hG (X c - piProj hG (X c)) = 0 := by
    have h := proj_add hG (piProj hG (X c)) (X c - piProj hG (X c))
    rw [add_sub_cancel, piProj_idem] at h
    have h' : piProj hG (X c) + piProj hG (X c - piProj hG (X c)) = piProj hG (X c) + 0 := by
      rw [add_zero]; exact h.symm
    exact add_left_cancel h'
  have h0 := ntr_mul_of_proj_zero hG hperp (hμ c)
  have hsplit : ntr (μ c * X c) = ntr (μ c * piProj hG (X c)) + ntr (μ c * (X c - piProj hG (X c))) := by
    rw [← ntr_add', ← Matrix.mul_add, add_sub_cancel]
  rw [hsplit, h0, add_zero]

/-- **The quadratic form of `Γ_S(𝐔, 0)` on the data** (`def:unit-walks`(iii)): for `μ` with values in `𝔤^c`,
`Σ_c ntr(μ(c)(Γ_Sν)(c)) = ⟨ĈR_Sμ, ÂĈR_Sν⟩`. -/
theorem gammaS_zero_pair_dat (hn : n < S.k) (ΩD : Set (Tor (ellT S.L S.mT)))
    (U : Config N (SequenceAverages.N0 (oldSeq S n))) {rM : ℝ}
    (σ : CoordSetting G (r0 (hS S) rM) (hS S) S.mT S.k n) (hc : σ.cset = Finset.univ.filter (· ∈ cO S n))
    (hbs : ∀ b ∈ bStarO S n, b ∈ σ.bStar) {Sb : Set Bd} (hSb : Sb ⊆ bStarO S n) {μ : Dat}
    (hμ : ∀ c, μ c ∈ G.lieC) (ν : Dat) :
    wpair (fun _ : LBond (oldSeq S n) => (1 : ℂ)) μ (GammaS hG S n ΩD U 0 σ Sb ν) =
      wpair (fun _ : LBond (oldSeq S n) => (1 : ℂ)) (chat S n σ.Vref (restrS S n Sb μ))
        (ahat S n hG ΩD U σ.Vref (chat S n σ.Vref (restrS S n Sb ν))) := by
  have hRμ : ∀ c, restrS S n Sb μ c ∈ G.lieC := fun c => by
    rw [restrS_apply]
    split_ifs
    · exact hμ c
    · exact (GaugeGroup.mem_lieCSubmodule hG).1 (zero_mem _)
  have e : GammaS hG S n ΩD U 0 σ Sb ν = restrS S n Sb (projD hG (oldSeq S n)
      (chatT S n σ.Vref (ahat S n hG ΩD U σ.Vref (chat S n σ.Vref (restrS S n Sb ν))))) :=
    gammaS_zero_dat hG hn ΩD U σ hc hbs hSb ν
  rw [e, wpair_restrS, wpair_projD hG hRμ, wpair_symm, chatT_spec, wpair_symm]

/-- **`def:unit-walks`(iii) at `𝐉 = 0`**: for `μ` with values in `𝔤^c`,
`Σ_c ntr(μ(c)(Γ_S(𝐔, 0)ν)(c)) = ⟨CR_Sμ, Δ^{(n)}CR_Sν⟩`. -/
theorem gammaS_zero_pair (hn : n < S.k) (ΩD : Set (Tor (ellT S.L S.mT)))
    (U : Config N (SequenceAverages.N0 (oldSeq S n))) {rM : ℝ}
    (σ : CoordSetting G (r0 (hS S) rM) (hS S) S.mT S.k n) (hc : σ.cset = Finset.univ.filter (· ∈ cO S n))
    (hbs : ∀ b ∈ bStarO S n, b ∈ σ.bStar) {Sb : Set Bd} (hSb : Sb ⊆ bStarO S n) {μ : Dat}
    (hμ : ∀ c, μ c ∈ G.lieC) (ν : Dat) :
    wpair (fun _ : LBond (oldSeq S n) => (1 : ℂ)) μ (GammaS hG S n ΩD U 0 σ Sb ν) =
      unitBil hG S n ΩD U 0 σ (σ.Cmap (formOfDataL S n Sb μ)) (σ.Cmap (formOfDataL S n Sb ν)) := by
  have hSbO : Sb ⊆ bO S n := fun b hb => Set.sdiff_subset (hSb hb)
  have hC : ∀ ξ : Dat, σ.Cmap (formOfDataL S n Sb ξ) =
      CmapV S n σ.Vref (formOfDataL S n (bO S n) (restrS S n Sb ξ)) := fun ξ => by
    have hX : ∀ μ' z, (μ', z) ∉ bStarO S n → formOfDataL S n Sb ξ μ' z = 0 := fun μ' z h =>
      formOfDataL_of_not ξ (b := (μ', z)) fun h' => h (hSb h')
    rw [Cmap_eq_CmapV_of σ hc hbs _ hX, formOfDataL_restrS hn hSbO]
  have hlift : ∀ B : Form1 N (nn (hS S) S.mT S.k n), (∀ μ' z, (μ', z) ∉ bO S n → B μ' z = 0) →
      formOfDataL S n (bO S n) (liftFL S n B) = B := fun B hB => by
    funext μ' z
    rw [formOfDataL_liftFL hn]
    split_ifs with h
    · rfl
    · exact (hB μ' z h).symm
  rw [gammaS_zero_pair_dat hG hn ΩD U σ hc hbs hSb hμ ν, hC, hC, unitBil_zero_eq,
    pF_eq_wpair hn _ _ (fun μ' z h => CmapV_supp hn σ.Vref _ μ' z h)]
  show wpair _ (liftFL S n (CmapV S n σ.Vref (formOfDataL S n (bO S n) (restrS S n Sb μ))))
    (liftFL S n (formOp hG S n ΩD U σ.Vref (formOfDataL S n (bO S n) (liftFL S n
      (CmapV S n σ.Vref (formOfDataL S n (bO S n) (restrS S n Sb ν))))))) = _
  rw [hlift _ (fun μ' z h => CmapV_supp hn σ.Vref _ μ' z h)]

omit [NeZero N] in
/-- **The bond hypothesis at the trivial configuration**, with `u = 1` and `A = 0`. -/
lemma bondHyp_oneC {h m : ℕ} [NeZero m] {rM : ℝ} (hrM : 0 < rM) (hm : 4 * h + 2 ≤ m) (y : Site m) (μ : Fin 4) :
    BondHyp G h rM y μ (RelativeAverage.oneC (N := N)) (fun _ => 1) 0 := by
  refine ⟨hm, fun _ _ => G.carrier.one_mem, rfl, fun _ _ _ => G.lie_subset_lieC G.zero_mem_lie,
    ?_, fun ν z _ => ?_⟩
  · rw [normC_zero]
    have := r0_pos (h := h) hrM
    have := Lr_pos h
    positivity
  · show (1 : (Matrix (Fin N) (Fin N) ℂ)ˣ) * 1 * 1⁻¹ = expU (Complex.I • (0 : Form1 N m) ν z)
    simp

omit [NeZero N] in
/-- The points within `3a_{n+1}` of `Ω_{n+1}` lie in every domain which is wide for the new sequence: for `n ≥ 1` in
`Ω_n ⊆ Ω₁`, for `n = 0` by the definition of a wide domain. -/
lemma near_of_isWide {S : SeqDom} {n : ℕ} (hn : n < S.k) (hRM : 4 * S.L ≤ S.R * S.L ^ S.mM)
    {ΩD : Set (Tor (ellT S.L S.mT))} (h : S.IsWide ΩD) :
    ∀ z, (∃ Y₀ ∈ S.Ω (n + 1), dist z Y₀ ≤ 3 * sp S.L S.k (n + 1)) → z ∈ ΩD := by
  rcases h with h | h
  · exact fun z _ => h ▸ Set.mem_univ z
  rintro z ⟨y, hy, hd⟩
  have hs1 := Lattices.sp_pos (k := S.k) S.Lpos 1
  rcases Nat.eq_zero_or_pos n with rfl | hn0
  · exact h z ⟨y, hy, hd.trans (by rw [zero_add]; linarith)⟩
  · have h1 : z ∈ S.Ω n := by simpa using S.layer_bonds_i_four hRM (Nat.succ_le_of_lt hn) hy hd
    exact h z ⟨z, S.Ω_anti hn0 h1, by rw [dist_self]; positivity⟩

/-- **`Γ_S` at the trivial pair is bounded below** (`lem:unit-form-trivial`, the last statement, through the
setting `bgSetting` with `b' = 𝖻(𝒪)`): at `𝐉 = 0` the form depends on the setting only through `V^{ref}` and `c'`
(`unitBil_zero_eq`, `Cmap_eq_CmapV_of`), so that for `μ` with values in `𝔤`,
`γ_fΣ_{b ∈ 𝖻^*(𝒪)}|R_Sμ(b)|² ≤ re Σ_c ntr(μ(c)(Γ_S(1, 0)μ)(c))`, `γ_f = (120·2^{17}L^{16})^{-1}`. -/
theorem gammaS_trivial_lower (hGc : IsClosed G.mats)
    (hconn : IsConnected (G.carrier : Set (Matrix (Fin N) (Fin N) ℂ)ˣ)) (R₀ : SeqDom) :
    ∃ M₁ R₁ : ℕ, ∃ ϱb : ℝ, ∀ (S : SeqDom) (n : ℕ), n < S.k → S.L = R₀.L →
      ∀ mc ≤ S.mM, M₁ ≤ S.L ^ mc →
      6 * S.L * R₁ * M₁ ≤ S.R * S.L ^ S.mM → ϱb ≤ ((S.R * S.L ^ S.mM : ℕ) : ℝ) → 10 * S.L ^ S.mM < S.L ^ S.mT →
      4 * S.L ≤ S.R * S.L ^ S.mM → S.Ω (n + 2) = ∅ →
      ∀ ΩD : Set (Tor (ellT S.L S.mT)), S.IsWide ΩD →
      (ΩD = Set.univ ∨ ∃ C : Set (Tor (ellT S.L S.mT)),
        C ⊆ Lattices.Lat (ellT S.L S.mT) (((S.L ^ mc : ℕ) : ℝ) * sp S.L S.k 0) ∧
        ΩD = ⋃ c ∈ C, Lattices.cell (((S.L ^ mc : ℕ) : ℝ) * sp S.L S.k 0) c) →
      ∀ {rM r : ℝ} (σ : CoordSetting G (r0 (hS S) rM) (hS S) S.mT S.k n), σ.Vref = RelativeAverage.oneC →
        σ.cset = Finset.univ.filter (· ∈ cO S n) → (∀ b ∈ bStarO S n, b ∈ σ.bStar) →
        1 ≤ hS S → 1 ≤ S.mT → 4 * hS S + 2 ≤ nn (hS S) S.mT S.k n →
        (∀ W : (Matrix (Fin N) (Fin N) ℂ)ˣ, W ∈ G.carrier → ‖(W : Matrix (Fin N) (Fin N) ℂ) - 1‖ ≤ r →
          (1 / Complex.I : ℂ) • LogM (W : Matrix (Fin N) (Fin N) ℂ) ∈ G.lie) →
        0 < rM → rM ≤ r / (16 * Lr (hS S)) →
        ∀ {Sb : Set (Fin 4 × Site (nn (hS S) S.mT S.k n))}, Sb ⊆ bStarO S n →
        ∀ μ : LBond (oldSeq S n) → Matrix (Fin N) (Fin N) ℂ, (∀ c, μ c ∈ G.lie) →
          ((120 : ℝ) * 2 ^ 17 * ((2 * hS S + 1 : ℕ) : ℝ) ^ 16)⁻¹ *
              ∑ b ∈ Finset.univ.filter (· ∈ bStarO S n), hs2 (formOfDataL S n Sb μ b.1 b.2) ≤
            (wpair (fun _ : LBond (oldSeq S n) => (1 : ℂ)) μ
              (GammaS hG S n ΩD RelativeAverage.oneC 0 σ Sb μ)).re := by
  obtain ⟨M₁, R₁, ϱb, h⟩ := unit_form_trivial_iii_final hG hGc hconn R₀
  refine ⟨M₁, R₁, ϱb, fun S n hn hL mc hmcM hmM hRm hϱ h10 hRM4 hΩ2 ΩD hW hcells rM r σ hV hc hbs hh hm hlev hlog hrM hrMr Sb hSb
    μ hμ => ?_⟩
  obtain ⟨-, h2⟩ := h S n hn hL mc hmcM hmM hRm hϱ h10 hRM4 hΩ2 ΩD (isWide_oldSeq n hW) hcells
    (near_of_isWide hn hRM4 hW)
  -- the setting with `b' = 𝖻(𝒪)` at the trivial configuration
  have hm' : 4 * hS S + 2 ≤ nn (hS S) S.mT S.k n := hlev
  let σ₀ := bgSetting (rM := rM) S n hn (RelativeAverage.oneC (N := N)) (fun _ _ => 1) (fun _ => 0)
    (fun c _ => bondHyp_oneC hrM hm' _ c.1) (fun _ _ => G.carrier.one_mem)
  have hμc : ∀ c, μ c ∈ G.lieC := fun c => G.lie_subset_lieC (hμ c)
  have hμt : ∀ μ' z, formOfDataL S n Sb μ μ' z ∈ G.lie := fun μ' z => by
    by_cases hb : (μ', z) ∈ Sb
    · rw [formOfDataL_of_mem hn (fun b hb => Set.sdiff_subset (hSb hb)) μ (b := (μ', z)) hb]
      exact hμ _
    · rw [formOfDataL_of_not μ (b := (μ', z)) hb]
      exact G.zero_mem_lie
  have key := h2 σ₀ rfl (bgSetting_cset) (bgSetting_bset) hh hm bgSetting_isReal hlog hrM hrMr
    (formOfDataL S n Sb μ) hμt
  -- `C` and the form agree for the two settings
  have hX : ∀ μ' z, (μ', z) ∉ bStarO S n → formOfDataL S n Sb μ μ' z = 0 := fun μ' z h' =>
    formOfDataL_of_not μ (b := (μ', z)) fun h'' => h' (hSb h'')
  have hC : σ.Cmap (formOfDataL S n Sb μ) = σ₀.Cmap (formOfDataL S n Sb μ) := by
    rw [Cmap_eq_CmapV_of σ hc hbs _ hX, Cmap_eq_CmapV_of σ₀ bgSetting_cset_eq
      (fun b hb => (bgSetting_bStar_iff b).2 hb) _ hX, hV]
    rfl
  have hform : unitBil hG S n ΩD RelativeAverage.oneC 0 σ (σ.Cmap (formOfDataL S n Sb μ))
      (σ.Cmap (formOfDataL S n Sb μ)) =
      unitForm hG S n ΩD RelativeAverage.oneC 0 σ₀ (σ₀.Cmap (formOfDataL S n Sb μ)) := by
    rw [hC, unitBil_zero_eq, hV, ← unitBil_self, unitBil_zero_eq]
    rfl
  have hsum : ∑ b ∈ Finset.univ.filter (· ∈ σ₀.bStar), hs2 (formOfDataL S n Sb μ b.1 b.2) =
      ∑ b ∈ Finset.univ.filter (· ∈ bStarO S n), hs2 (formOfDataL S n Sb μ b.1 b.2) :=
    Finset.sum_congr (Finset.filter_congr fun b _ => bgSetting_bStar_iff b) fun _ _ => rfl
  rw [gammaS_zero_pair hG hn ΩD RelativeAverage.oneC σ hc hbs hSb hμc μ, hform, ← hsum]
  exact key

end WalkFamilies
end CoreLean

end
