module

public import CoreLean.MovedPlaquette
public import CoreLean.NearConj
public import CoreLean.WilsonLoop.Core.ComparisonAverages

@[expose] public section

/-!
# The plaquettes of two critical fields of nested sequences

Core (`BALABAN_CORE.tex`), `lem:two-minimisers`(ii): the plaquettes of two minimal configurations whose data differ by `e^{iB}` differ, in the units of the layer, by the size of `B` with a factor which
decays in the distance from the support of `B`.

* `exists_plaq_gauged_move`: the plaquettes of `(e^{ia₀A}U₀)^w` for a small form `A` with small covariant differences.
* `exists_comparison_plaquettes`: the bound for two critical fields of nested sequences.
-/

open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean.WilsonLoop

open Lattices SeqDom SequenceAverages SequenceIndex MultiscaleAverages LatticePaths RelativeAverage RetainedGauge RetainedUnit AverageHolo
  PairConcrete RetainedAdmissiblePair WalkLocal RetainedVariational

variable {N : ℕ}

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "GLN" => (Matrix (Fin N) (Fin N) ℂ)ˣ
local notation "Fine[" S "]" => Site (SequenceAverages.N0 S)
local notation "Cfg[" S "]" => Config N (SequenceAverages.N0 S)
local notation "Forms[" S "]" => Form1 N (SequenceAverages.N0 S)

/-- **The plaquettes of a gauged move** (`cor:moved-plaquette` with the transformation of `eq:moved-minimiser`): if the form `A` is at most `t` in the units of the layers on the determining blocks of the
corners `x`, `x + e_μ`, `x + e_ν` of a plaquette of the support in `Ω_l`, and its covariant differences at `x` are at most `t`, then the plaquettes of `(e^{ia₀A}U₀)^w` and of `U₀` differ in size by at most
`C t (a₀/a_l)²`. -/
theorem exists_plaq_gauged_move [NeZero N] {G : GaugeGroup N} (hG : G.LieInput) (hGc : IsClosed G.mats) (h : ℕ) (hh : 1 ≤ h) :
    ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ (S : SeqDom), hS S = h → 2 * S.L ≤ S.R * S.L ^ S.mM → ∀ (W : Set Fine[S]), SupportCollar S W →
      ∀ (U₀ : Cfg[S]) (α : ℝ), LatticeKappa.IsGField G U₀ → 0 ≤ α → (S.L : ℝ) ^ 2 * α ≤ c → RetainedBaseFieldBounds hG W U₀ α →
      ∀ (A : Forms[S]), (∀ μ x, vectorBlockSpacing S x * ‖A μ x‖ ≤ c) →
      ∀ (μ ν : Fin 4) (x : Fine[S]) (l : ℕ), l ≤ S.k → PlaqIn (W ∩ S.toDomSeq.Ω l) μ ν x →
      ∀ (t : ℝ), 0 ≤ t → t ≤ c →
        (∀ ρ z, SmallFieldBlocks.bc S.toDomSeq z = SmallFieldBlocks.bc S.toDomSeq x ∨ SmallFieldBlocks.bc S.toDomSeq z = SmallFieldBlocks.bc S.toDomSeq (x + unit _ μ) ∨
          SmallFieldBlocks.bc S.toDomSeq z = SmallFieldBlocks.bc S.toDomSeq (x + unit _ ν) → vectorBlockSpacing S z * ‖A ρ z‖ ≤ t) →
        (∀ i, vectorBlockSpacing S x ^ 2 * ‖retainedBackgroundGradient U₀ A i x‖ ≤ t) →
        let Z := moveC U₀ (aC S • A)
        hs (((plaq (Z.gauge (principalAdmissibleTransformation S .mean U₀ Z)) μ ν x : GLN) : Mat) - 1) ≤
            hs (((plaq U₀ μ ν x : GLN) : Mat) - 1) + C * t * (a0 S / sp S.L S.k l) ^ 2 ∧
          hs (((plaq U₀ μ ν x : GLN) : Mat) - 1) ≤
            hs (((plaq (Z.gauge (principalAdmissibleTransformation S .mean U₀ Z)) μ ν x : GLN) : Mat) - 1) + C * t * (a0 S / sp S.L S.k l) ^ 2 := by
  obtain ⟨c₄, c₄', cSmall, C₁, C₂, hc₄, -, hcS, hC₁, hC₂, -, -, -, hPair⟩ :=
    retained_admissible_pair_small_fields_of_block_charts G hGc h hh one_pos
  have hN1 : 1 ≤ N := NeZero.one_le
  have hsN := Real.sqrt_nonneg (N : ℝ)
  set P := pairSizeConstant c₄ C₁ C₂ with hPdef
  have hP0 : 0 < P := lt_of_lt_of_le (by positivity : 0 < 32 * C₁ + 4 * C₂) (le_max_left _ _)
  set c := min (min (cSmall / 2) (1 / P)) (min (1 / (12 * C₁)) (1 / (512 * (Real.sqrt N + 1)))) with hc
  have k1 : c ≤ cSmall / 2 := (min_le_left _ _).trans (min_le_left _ _)
  have k2 : c ≤ 1 / P := (min_le_left _ _).trans (min_le_right _ _)
  have k3 : c ≤ 1 / (12 * C₁) := (min_le_right _ _).trans (min_le_left _ _)
  have k4 : c * (512 * (Real.sqrt N + 1)) ≤ 1 := (le_div_iff₀ (by positivity)).1 ((min_le_right _ _).trans (min_le_right _ _))
  have hc0 : 0 < c := lt_min (lt_min (by positivity) (by positivity)) (lt_min (by positivity) (by positivity))
  have hcN : Real.sqrt N * c ≤ 1 / 512 := by linarith only [k4, hc0]
  have hc1 : c ≤ 1 / 512 := by linarith only [k4, mul_nonneg hsN hc0.le]
  refine ⟨c, 180 * C₁ + 40, hc0, by positivity, ?_⟩
  intro S hSh hRM W hW U₀ α hU₀ hα hαc hB A hA μ ν x l hl hx t ht htc hAt hDt Z
  have hL1 : (1 : ℝ) ≤ S.L := by exact_mod_cast S.Lpos
  have ha0 : 0 < a0 S := a0_pos S
  have hαc' : α ≤ c := (le_mul_of_one_le_left hα (one_le_pow₀ hL1)).trans hαc
  have h0 : moveC U₀ (aC S • (0 : Forms[S])) = U₀ := by
    funext ρ x
    simp only [moveC, smul_zero, Pi.zero_apply, expU_zero, one_mul]
  have hPA := (hPair S hSh U₀ 0 A α hα (hαc.trans (k1.trans (by linarith only [hcS]))) hU₀
    (determiningBlockPlaquetteChart_of_support hG hRM hW hα hB) fun ρ x =>
      ⟨by rw [Pi.zero_apply, Pi.zero_apply, norm_zero, mul_zero]; positivity, (hA ρ x).trans k1⟩).1
  have hprin : principalAdmissibleTransformation S .mean U₀ Z = pairTransformation S U₀ 0 A := by
    funext x
    have h1 := hPA.principal x
    simp only [h0] at h1
    exact h1
  -- the transformation at `x`
  set u := pairTransformation S U₀ 0 A x with hu
  have hC₁t : 0 ≤ C₁ * t := by positivity
  have hsize : ‖(u : Mat) - 1‖ ≤ 12 * C₁ * t ∧ ‖((u⁻¹ : GLN) : Mat) - 1‖ ≤ 12 * C₁ * t := by
    set p := determiningBlockOfFine S x
    have hxp := mem_determiningBlockOfFine S x
    rcases Nat.eq_zero_or_pos p.val.1 with hp | hp
    · have h1 : u = 1 := hPA.scale_zero p hp x hxp
      rw [h1, _root_.inv_one, Units.val_one, sub_self, norm_zero]
      have : 0 ≤ 12 * C₁ * t := by linarith only [hC₁t]
      exact ⟨this, this⟩
    · obtain ⟨y, -, -, hbc⟩ := determiningBlock_fine_centre S p
      have s1 : admissibleBlockFieldSize S p A ≤ t := admissibleBlockFieldSize_le ht fun ρ z hz _ => by
        rw [← determiningBlock_local_spacing S p z hz]
        exact hAt ρ z (Or.inl ((hbc z hz).trans (hbc x hxp).symm))
      have s2 : admissibleBlockFieldSize S p (0 : Forms[S]) ≤ 0 := admissibleBlockFieldSize_le le_rfl fun ρ z _ _ => by
        rw [Pi.zero_apply, Pi.zero_apply, norm_zero, mul_zero]
      have hPt : P * admissibleBlockFieldSize S p A ≤ 1 := by
        have := (le_div_iff₀ hP0).1 ((s1.trans htc).trans k2); linarith only [this]
      obtain ⟨h1, h2, -⟩ := hPA.size p hp hPt ((mul_nonpos_of_nonneg_of_nonpos hP0.le s2).trans zero_le_one) x hxp
      have h3 := mul_le_mul_of_nonneg_left s1 (by positivity : 0 ≤ 12 * C₁)
      exact ⟨h1.trans h3, h2.trans h3⟩
  -- the plaquette of the move
  have hsp : ∀ z ∈ S.toDomSeq.Ω l, sp S.L S.k l ≤ vectorBlockSpacing S z := fun z hz => by
    have h1 : sp S.L S.k l = a0 S * (S.L : ℝ) ^ l := by simp [sp, a0, mul_comm]
    rw [h1]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hL1 ((S.toDomSeq.mem_iff z l).1 hz)) ha0.le
  have hsl : 0 < sp S.L S.k l := Lattices.sp_pos S.Lpos l
  have hal : a0 S ≤ sp S.L S.k l := by
    have h1 : sp S.L S.k l = (S.L : ℝ) ^ l * a0 S := by simp [sp, a0]
    rw [h1]
    exact le_mul_of_one_le_left ha0.le (one_le_pow₀ hL1)
  have hAl : ∀ ρ z, z ∈ S.toDomSeq.Ω l → vectorBlockSpacing S z * ‖A ρ z‖ ≤ t → sp S.L S.k l * ‖A ρ z‖ ≤ t := fun ρ z hz h1 =>
    (mul_le_mul_of_nonneg_right (hsp z hz) (norm_nonneg _)).trans h1
  have hDl : ∀ i, sp S.L S.k l ^ 2 * ‖retainedBackgroundGradient U₀ A i x‖ ≤ t := fun i =>
    (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hsl.le (hsp x hx.1.2) 2) (norm_nonneg _)).trans (hDt i)
  have hbase := (hB l hl).1 μ ν x hx
  have hmp := MovedPlaquette.moved_plaquette G hN1 U₀ hU₀ A μ ν x ha0 hal hα ht hbase (hAl μ x hx.1.2 (hAt μ x (Or.inl rfl)))
    (hAl ν _ hx.2.1.2 (hAt ν _ (Or.inr (Or.inl rfl)))) (hAl μ _ hx.2.2.1.2 (hAt μ _ (Or.inr (Or.inr rfl)))) (hAl ν x hx.1.2 (hAt ν x (Or.inl rfl)))
    (hDl (μ, ν)) (hDl (ν, μ)) ((mul_le_mul_of_nonneg_left hαc' hsN).trans hcN) (htc.trans hc1)
  set q := (a0 S / sp S.L S.k l) ^ 2 with hq
  have hq0 : 0 ≤ q := sq_nonneg _
  have hq1 : hs (((plaq Z μ ν x : GLN) : Mat) - 1) ≤ hs (((plaq U₀ μ ν x : GLN) : Mat) - 1) + 10 * t * q := by
    have e : ((plaq Z μ ν x : GLN) : Mat) - 1 = (((plaq Z μ ν x : GLN) : Mat) - ((plaq U₀ μ ν x : GLN) : Mat)) + (((plaq U₀ μ ν x : GLN) : Mat) - 1) := by abel
    rw [e, add_comm (hs (((plaq U₀ μ ν x : GLN) : Mat) - 1))]
    exact (hs_add_le _ _).trans (add_le_add_left (hmp.1.trans hmp.2) _)
  -- the transformation of the plaquette
  set s := 12 * C₁ * t with hs'
  have hs0 : 0 ≤ s := by rw [hs']; positivity
  have hs1 : s ≤ 1 := by
    have := (le_div_iff₀ (by positivity : (0 : ℝ) < 12 * C₁)).1 (htc.trans k3); rw [hs']; linarith only [this]
  have hn : ∀ {X : Mat}, ‖X - 1‖ ≤ s → ‖X‖ ≤ 1 + s := fun {X} h1 => by
    have h2 := norm_add_le (X - 1) 1
    rw [sub_add_cancel, norm_one] at h2
    linarith only [h1, h2]
  have hQ0 := hs_nonneg (((plaq Z μ ν x : GLN) : Mat) - 1)
  have hP1 : hs (((plaq U₀ μ ν x : GLN) : Mat) - 1) ≤ q :=
    hbase.trans (mul_le_of_le_one_left hq0 (hαc'.trans (hc1.trans (by norm_num))))
  have hg := hs_plaq_gauge_le Z (principalAdmissibleTransformation S .mean U₀ Z) μ ν x
  rw [hprin, ← hu] at hg
  rw [hprin]
  have hprod : ‖(u : Mat)‖ * ‖((u⁻¹ : GLN) : Mat)‖ ≤ 1 + 3 * s := by
    refine (mul_le_mul (hn hsize.1) (hn hsize.2) (norm_nonneg _) (by linarith only [hs0])).trans ?_
    have := mul_le_of_le_one_left hs0 hs1
    linarith only [this]
  have hst : s * (t * q) ≤ t * q := mul_le_of_le_one_left (mul_nonneg ht hq0) hs1
  have hF : hs (((plaq (Z.gauge (pairTransformation S U₀ 0 A)) μ ν x : GLN) : Mat) - 1) ≤ hs (((plaq U₀ μ ν x : GLN) : Mat) - 1) + 3 * (s * q) + 40 * (t * q) := by
    calc _ ≤ (1 + 3 * s) * hs (((plaq Z μ ν x : GLN) : Mat) - 1) := hg.trans (mul_le_mul_of_nonneg_right hprod hQ0)
      _ ≤ (1 + 3 * s) * (hs (((plaq U₀ μ ν x : GLN) : Mat) - 1) + 10 * t * q) := mul_le_mul_of_nonneg_left hq1 (by linarith only [hs0])
      _ = hs (((plaq U₀ μ ν x : GLN) : Mat) - 1) + 3 * (s * hs (((plaq U₀ μ ν x : GLN) : Mat) - 1)) + 10 * (t * q) + 30 * (s * (t * q)) := by ring
      _ ≤ _ := by linarith only [mul_le_mul_of_nonneg_left hP1 hs0, hst]
  have htq : 0 ≤ t * q := mul_nonneg ht hq0
  have hsq : s * q = 12 * (C₁ * (t * q)) := by rw [hs']; ring
  have hCq : 0 ≤ C₁ * (t * q) := mul_nonneg hC₁.le htq
  have eC : (180 * C₁ + 40) * t * q = 180 * (C₁ * (t * q)) + 40 * (t * q) := by ring
  refine ⟨by rw [eC]; linarith only [hF, hsq, hCq], ?_⟩
  -- the other direction: `U₀` from the move, and the move from its gauge transform
  have hq2 : hs (((plaq U₀ μ ν x : GLN) : Mat) - 1) ≤ hs (((plaq Z μ ν x : GLN) : Mat) - 1) + 10 * t * q := by
    have e : ((plaq U₀ μ ν x : GLN) : Mat) - 1 = -(((plaq Z μ ν x : GLN) : Mat) - ((plaq U₀ μ ν x : GLN) : Mat)) + (((plaq Z μ ν x : GLN) : Mat) - 1) := by abel
    rw [e, add_comm (hs (((plaq Z μ ν x : GLN) : Mat) - 1))]
    exact (hs_add_le _ _).trans (add_le_add_left ((SupportCont.hs_neg _).trans_le (hmp.1.trans hmp.2)) _)
  set QF := hs (((plaq (Z.gauge (pairTransformation S U₀ 0 A)) μ ν x : GLN) : Mat) - 1) with hQF
  have hQF0 : 0 ≤ QF := hs_nonneg _
  have hZ : hs (((plaq Z μ ν x : GLN) : Mat) - 1) ≤ (1 + 3 * s) * QF := by
    have e : ((plaq Z μ ν x : GLN) : Mat) - 1 = ((u⁻¹ : GLN) : Mat) * ((((plaq (Z.gauge (pairTransformation S U₀ 0 A)) μ ν x : GLN) : Mat) - 1) * (u : Mat)) := by
      have e1 : plaq Z μ ν x = u⁻¹ * plaq (Z.gauge (pairTransformation S U₀ 0 A)) μ ν x * u := by rw [plaq_gauge, ← hu]; group
      rw [e1, Units.val_mul, Units.val_mul, sub_mul, mul_sub, one_mul, Units.inv_mul, mul_assoc]
    rw [e]
    refine (hs_mul_le_opNorm_mul_hs _ _).trans ((mul_le_mul_of_nonneg_left (hs_mul_le_hs_mul_opNorm _ _) (norm_nonneg _)).trans ?_)
    calc _ = ‖(u : Mat)‖ * ‖((u⁻¹ : GLN) : Mat)‖ * QF := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right hprod hQF0
  have hQF5 : QF ≤ 5 * q := by
    have h1 : s * q ≤ q := mul_le_of_le_one_left hq0 hs1
    have h2 : t * q ≤ 1 / 512 * q := mul_le_mul_of_nonneg_right (htc.trans hc1) hq0
    linarith only [hF, hP1, h1, h2, hq0]
  have hsQ : s * QF ≤ 5 * (s * q) := by have := mul_le_mul_of_nonneg_left hQF5 hs0; linarith only [this]
  rw [eC]
  linarith only [hq2, hZ, hsQ, hsq, htq]

/-- **`lem:two-minimisers`(ii) for two critical fields of nested sequences**, in the setting of `exists_comparison_averages`: `U` is a critical field of a sequence `S` on a support, `X` a critical field of
a sequence `T` whose domains lie in those of `S`, on a smaller support, with the data `e^{iB}V₀` for the averages `V₀` of `U`, in the axial gauge relative to `U`. The plaquettes of `X` and of `U` in the
support in `Ω_l` differ in size by at most `C e^{-½δ d} ‖B‖ (a₀/a_l)²`, where `d` is a lower bound of the distances of its corners `x`, `x + e_μ`, `x + e_ν` from the support of `B`. -/
theorem exists_comparison_plaquettes [NeZero N] (R : SeqDom) {G : GaugeGroup N} (hG : G.LieInput) (hGc : IsClosed G.mats)
    (hconn : IsConnected (G.carrier : Set GLN)) (mMin : ℕ) :
    ∃ (m₁ R₁ R₂ : ℕ) (a₀ εMax B₃ r δ ϱ C : ℝ), mMin ≤ m₁ ∧ 2 ≤ m₁ ∧ 21 * R.L ≤ R₁ ∧ R.L * (20 + 5 * R₁) + 6 ≤ R₂ ∧
      0 < a₀ ∧ 0 < εMax ∧ 1 ≤ B₃ ∧ 0 < r ∧ 0 < δ ∧ 0 < C ∧
    ∀ (S T : SeqDom), T.L = R.L → (hL : S.L = T.L) → (hk : S.k = T.k) → (hT : S.mT = T.mT) →
      T.mM = m₁ → R₂ ≤ T.R → 10 * T.L ^ T.mM < T.L ^ T.mT → ϱ ≤ ((T.R * T.L ^ T.mM : ℕ) : ℝ) →
    ∀ (W₁ : Set Fine[S]) (W₀ : Set (Tor (ellT T.L T.mT))), RetainedSupportWideCollar T m₁ R₂ W₀ →
      SupportCollar S W₁ → 2 * S.L ≤ S.R * S.L ^ S.mM →
      (∃ C : Set (Tor (ellT T.L T.mT)), C ⊆ Lat (ellT T.L T.mT) (sM T 0) ∧ W₀ = ⋃ x ∈ C, cell (sM T 0) x) →
    ∀ U : SupportedConfig S W₁ N, SupportedRegularField S hG W₁ U a₀ → SupportedCriticalField S hG W₁ U →
    let e := retained_comparison_lattice_size S T hL hk hT
    let W := T.ef ⁻¹' W₀
    let U' : Cfg[T] := e ▸ supportedConfigValue S W₁ U
    let V₀ := layerData T U'
    (∀ j (x : Fine[S]), T.ef (e ▸ x) ∈ T.Ω j → S.ef x ∈ S.Ω j) →
    (∀ x : Fine[T], x ∈ W → (e.symm ▸ x : Fine[S]) ∈ W₁) →
    ∀ ε : ℝ, 0 ≤ ε → ε ≤ εMax → SupportedRegularData T W V₀ ε →
    ∀ B : LBond T → Mat, (∀ c, B c ∈ G.lie) → ‖B‖ ≤ r →
    ∀ X : SupportedConfig T W N, X ∈ SupportedDataFibre T W (retainedBackgroundMovedData V₀ B) →
      SupportedRegularField T hG W X a₀ → SupportedCriticalField T hG W X →
      InAxialGauge T .mean U' (supportedConfigValue T W X) →
    ∀ (μ ν : Fin 4) (x : Fine[T]) (l : ℕ), l ≤ T.k → PlaqIn (W ∩ T.toDomSeq.Ω l) μ ν x →
    ∀ d : ℝ, 0 ≤ d →
      (∀ z, z = x ∨ z = x + unit _ μ ∨ z = x + unit _ ν → ∀ c, B c ≠ 0 → d ≤ T.dF (SmallFieldBlocks.bc T.toDomSeq z) (BlockFormDirichlet.LayerBump.initialFine T c)) →
      hs (((plaq (supportedConfigValue T W X) μ ν x : GLN) : Mat) - 1) ≤
          hs (((plaq U' μ ν x : GLN) : Mat) - 1) + C * (Real.exp (-(δ / 2) * d) * ‖B‖) * (a0 T / sp T.L T.k l) ^ 2 ∧
        hs (((plaq U' μ ν x : GLN) : Mat) - 1) ≤
          hs (((plaq (supportedConfigValue T W X) μ ν x : GLN) : Mat) - 1) + C * (Real.exp (-(δ / 2) * d) * ‖B‖) * (a0 T / sp T.L T.k l) ^ 2 := by
  classical
  have hh : 1 ≤ hS R := by
    change 1 ≤ (R.L - 1) / 2
    have := R.three_le_L; omega
  obtain ⟨m₁, R₁, R₂, aV0, εMax, ε', B₃, r, δ, B₆, ϱ, Ctm, hm₁, hm₂, hR₁, hR₂, haV0, -,
      hεMax, -, hB₃, hr, hδ,
    hB₆, -, hCmp⟩ := retained_minimiser_comparison_and_two_moves R hG hGc hconn mMin le_rfl one_pos
  obtain ⟨cA, CA, hcA, hCA, hPl⟩ := exists_plaq_gauged_move hG hGc (hS R) hh
  obtain ⟨cX, hcX, hAx⟩ := retained_support_axial_chart G hG hGc (hS R) hh
  have hLp : (0 : ℝ) < R.L := by exact_mod_cast R.Lpos
  have hB₃p : 0 < B₃ := zero_lt_one.trans_le hB₃
  set K := 16 * (B₆ + 48 * Real.exp (4 * δ)) * (R.toContSeq).c1 (1 / 2) δ with hK
  have hc1 : 0 < (R.toContSeq).c1 (1 / 2) δ := by
    unfold Summation.ContSeq.c1
    have : (0 : ℝ) < R.toContSeq.L := hLp
    positivity
  have hK0 : 0 < K := by positivity
  set a₀ := min aV0 (min cX cA / (R.L : ℝ) ^ 2) with ha₀
  have ha₀0 : 0 < a₀ := lt_min haV0 (div_pos (lt_min hcX hcA) (by positivity))
  have ha₀c : (R.L : ℝ) ^ 2 * a₀ ≤ min cX cA := by
    have := (le_div_iff₀ (by positivity : (0 : ℝ) < (R.L : ℝ) ^ 2)).1 (min_le_right aV0 (min cX cA / (R.L : ℝ) ^ 2))
    rw [mul_comm]; exact this
  refine ⟨m₁, R₁, R₂, a₀, min εMax (a₀ / B₃), B₃, min r (cA / K), δ, ϱ, CA * K, hm₁, hm₂, hR₁, hR₂, ha₀0,
    lt_min hεMax (by positivity), hB₃, lt_min hr (by positivity), hδ, by positivity, ?_⟩
  intro S T hTL hL hk hT hM hRT hLarge hϱ W₁ W₀ hW hW₁ hRM₁ hGrid U hReg hCrit e W U' V₀ hNest hSub ε hε hεMax' hData B hBlie hBr
    X hXdata hXreg hXcrit hXax μ ν x l hl hx d hd hdist
  have hhT : hS T = hS R := by unfold hS; rw [hTL]
  obtain ⟨Ω, Z, U₀, hΩ, D, F₀, -, -, hC, -, -, hOrb⟩ := hCmp S T hTL hL hk hT hM hRT hLarge hϱ W₁ W₀
      hW hW₁ hRM₁ hGrid U
    (retained_supported_regularField_mono hG S W₁ U (min_le_left _ _) hReg) hCrit hNest hSub ε hε (hεMax'.trans (min_le_left _ _)) hData
  replace hOrb := (hOrb B (hBr.trans (min_le_left _ _)) hBlie).2.1
  obtain ⟨-, hU'reg, hU₀, hMove⟩ := hC
  subst hU₀
  obtain ⟨-, -, hDecay, hReal⟩ := hMove B (fun c => G.lie_subset_lieC (hBlie c)) (hBr.trans (min_le_left _ _))
  obtain ⟨hCmin, hCax⟩ := hReal hBlie
  have hRgeom : T.L * (20 + 5 * R₁) + 6 ≤ R₂ := by rwa [hTL]
  have hR2 : 2 * T.L ≤ T.R := by
    have : 2 * T.L ≤ T.L * (20 + 5 * R₁) := by rw [Nat.mul_comm 2]; exact Nat.mul_le_mul_left _ (by omega)
    omega
  have hRM : 2 * T.L ≤ T.R * T.L ^ T.mM := hR2.trans (Nat.le_mul_of_pos_right _ (pow_pos T.Lpos _))
  have hcol : SupportCollar T W := fun x z hz hx => by
    by_contra hxW
    refine absurd (hx.trans ?_) (not_le.2 (hW (T.ef x) hxW z hz))
    refine mul_le_mul_of_nonneg_right ?_ (Lattices.sp_pos T.Lpos _).le
    have h1 : 2 ≤ R₂ * T.L ^ m₁ := (by omega : 2 ≤ R₂).trans (Nat.le_mul_of_pos_right _ (pow_pos T.Lpos _))
    exact_mod_cast h1
  have hmT : 2 ≤ T.mT := by
    have h1 : T.L ^ T.mM < T.L ^ T.mT := lt_of_le_of_lt (Nat.le_mul_of_pos_left _ (by norm_num)) hLarge
    have h2 := (Nat.pow_lt_pow_iff_right (by have := T.three_le_L; omega)).1 h1
    omega
  -- the base
  have hU'G : LatticeKappa.IsGField G U' := fun i x => by
    have h1 := supportedConfigValue_isGField S G W₁ U hReg.1 i (e.symm ▸ x)
    rwa [← comparison_cast_config_apply e (supportedConfigValue S W₁ U) i x] at h1
  have hαb : B₃ * ε ≤ a₀ := by
    have := (le_div_iff₀ hB₃p).1 (hεMax'.trans (min_le_right _ _)); linarith only [this]
  have hU'reg' := retained_supported_regularField_mono hG T W _ hαb hU'reg
  have hbounds := retained_support_bounds_of_restriction hG T W U' hU'reg'
  have hTc : (T.L : ℝ) ^ 2 * a₀ ≤ min cX cA := by rw [hTL]; exact ha₀c
  -- `X` is the moved field
  set A := retainedSupportMovedForm hG W Ω hΩ U' V₀ D F₀ B with hA
  set Y := moveC U' (aC T • A) with hYdef
  set F := Y.gauge (principalAdmissibleTransformation T .mean U' Y) with hFdef
  set P := supportedConfigValue T W (restrictSupport T W U') with hP
  have hXmin := hOrb.minimum_of_critical X hXdata (retained_supported_regularField_mono hG T W X (min_le_left _ _) hXreg) hXcrit
  have hXX : restrictSupport T W (supportedConfigValue T W X) = X := support_config_restrict T W X
  have hEq : restrictSupport T W (supportedConfigValue T W X) = restrictSupport T W F := by
    refine hOrb.axial_minimum_unique W hcol hRM P (supportedConfigValue T W X) F
      (hAx T hhT hRM W hcol _ a₀ ha₀0.le (hTc.trans (min_le_left _ _)) hU'reg') ?_ ?_ hCmin ?_ ?_
    · rw [hXX]
      exact hAx T hhT hRM W hcol X a₀ ha₀0.le (hTc.trans (min_le_left _ _)) hXreg
    · rw [hXX]; exact hXmin
    · exact retained_support_axial_congr W hcol hRM U' P _ _ (support_config_restrict T W _).symm rfl hXax
    · exact retained_support_axial_congr W hcol hRM U' P _ _ (support_config_restrict T W _).symm rfl hCax
  -- the size of the form
  have hform : ∀ ρ x (s : ℝ), 0 ≤ s → (∀ c, B c ≠ 0 → s ≤ T.dF (SmallFieldBlocks.bc T.toDomSeq x) (BlockFormDirichlet.LayerBump.initialFine T c)) →
      vectorBlockSpacing T x * ‖A ρ x‖ ≤ K * (Real.exp (-(δ / 2) * s) * ‖B‖) ∧ ∀ i, vectorBlockSpacing T x ^ 2 * ‖retainedBackgroundGradient U' A i x‖ ≤ K * (Real.exp (-(δ / 2) * s) * ‖B‖) := by
    intro ρ x s hs hsd
    obtain ⟨h1, h2⟩ := hDecay ⟨SmallFieldBlocks.bc T.toDomSeq x, Finset.mem_image.2 ⟨x, Finset.mem_univ _, rfl⟩⟩ x rfl
    have hva : vectorBlockSpacing T x = sp T.L T.k (T.toDomSeq.sc (SmallFieldBlocks.bc T.toDomSeq x)) := by
      rw [SmallFieldBlocks.sc_bc, vectorBlockSpacing]
      simp [sp, a0, mul_comm]
    rw [hva]
    have ha : 0 < sp T.L T.k (T.toDomSeq.sc (SmallFieldBlocks.bc T.toDomSeq x)) := Lattices.sp_pos T.Lpos _
    have h7 : 2 * (B₆ + 48 * Real.exp (4 * δ)) * retainedComparisonMoment T δ (Finset.univ.filter fun c => B c ≠ 0) B
        ⟨SmallFieldBlocks.bc T.toDomSeq x, Finset.mem_image.2 ⟨x, Finset.mem_univ _, rfl⟩⟩ ≤ K * (Real.exp (-(δ / 2) * s) * ‖B‖) := by
      refine h2.trans ?_
      rw [SFBounds.c1_congr hTL, mul_assoc, ← hK]
      refine mul_le_mul_of_nonneg_left ?_ hK0.le
      by_cases hB0 : ∃ c, B c ≠ 0
      · refine mul_le_mul_of_nonneg_right (Real.exp_le_exp.2 ?_) (norm_nonneg _)
        have h5 : s ≤ retainedDirectionDistance T (Finset.univ.filter fun c => B c ≠ 0) (SmallFieldBlocks.bc T.toDomSeq x) := by
          obtain ⟨c, hc⟩ := hB0
          refine le_csInf ⟨_, c, by simpa using hc, rfl⟩ ?_
          rintro _ ⟨c', hc', rfl⟩
          exact hsd c' (by simpa using hc')
        have h6 := mul_le_mul_of_nonneg_left h5 (half_pos hδ).le
        linarith only [h6]
      · have h5 : B = 0 := funext fun c => by_contra fun hc => hB0 ⟨c, hc⟩
        rw [h5, norm_zero, mul_zero, mul_zero]
    have p1 := mul_nonneg ha.le (norm_nonneg fun i => A i x)
    have p2 := mul_nonneg (pow_pos ha 2).le (norm_nonneg fun i => retainedBackgroundGradient U' A i x)
    have p3 := mul_nonneg (pow_pos ha 3).le (norm_nonneg fun i => Ds2 (aC T) U' (D1 (aC T) U' A) i x)
    have p4 := mul_nonneg (pow_pos ha 3).le (norm_nonneg fun i => Lap (aC T) U' (A i) x)
    have h8 := h1.trans h7
    refine ⟨(mul_le_mul_of_nonneg_left (norm_le_pi_norm (fun i => A i x) ρ) ha.le).trans ?_, fun i =>
      (mul_le_mul_of_nonneg_left (norm_le_pi_norm (fun i => retainedBackgroundGradient U' A i x) i) (pow_pos ha 2).le).trans ?_⟩
    · linarith only [h8, p2, p3, p4]
    · linarith only [h8, p1, p3, p4]
  have hsmall : ∀ s : ℝ, 0 ≤ s → K * (Real.exp (-(δ / 2) * s) * ‖B‖) ≤ cA := fun s hs => by
    have h1 : Real.exp (-(δ / 2) * s) ≤ 1 := Real.exp_le_one_iff.2 (by have := mul_nonneg (half_pos hδ).le hs; linarith only [this])
    have h2 := (le_div_iff₀ hK0).1 (hBr.trans (min_le_right _ _))
    have h3 := mul_le_mul_of_nonneg_left (mul_le_of_le_one_left (norm_nonneg B) h1) hK0.le
    linarith only [h2, h3]
  have hW₂ : PlaqIn W μ ν x := ⟨hx.1.1, hx.2.1.1, hx.2.2.1.1, hx.2.2.2.1⟩
  have hpl : plaq (supportedConfigValue T W X) μ ν x = plaq F μ ν x := support_plaq_local T _ _ μ ν x fun b hb =>
    congrFun hEq ⟨b, (supportPlaquetteLinks_inside T W μ ν x).2 hW₂ hb⟩
  rw [hpl, mul_assoc CA]
  refine hPl T hhT hRM W hcol U' a₀ hU'G ha₀0.le (hTc.trans (min_le_right _ _)) hbounds A
    (fun ρ x => (hform ρ x 0 le_rfl fun c _ => T.dF_nonneg _ _).1.trans (hsmall 0 le_rfl)) μ ν x l hl hx _ (by positivity)
    (hsmall d hd) (fun ρ z hz => (hform ρ z d hd ?_).1) (hform μ x d hd (hdist x (Or.inl rfl))).2
  rcases hz with h | h | h <;> rw [h]
  · exact hdist x (Or.inl rfl)
  · exact hdist _ (Or.inr (Or.inl rfl))
  · exact hdist _ (Or.inr (Or.inr rfl))

end CoreLean.WilsonLoop
