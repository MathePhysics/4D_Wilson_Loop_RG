module

public import CoreLean.WilsonLoop.Core.LayerLift
public import CoreLean.WilsonLoop.Core.MovedLevelsLieValued
public import CoreLean.WilsonLoop.Core.SupportInnerDomain
public import CoreLean.WilsonLoop.ForMathlib.LinearAlgebra.FiniteDimensional.RingInverse
public import CoreLean.WilsonLoop.GaugeGroup.Connected
public import CoreLean.WilsonLoop.GaugeGroup.PreservesLie

/-!
# The adjoint of the lift of a datum on a bond

The source `eq:cut-source` has the data `μ(c) = I_c^*J`, with the lift `I_c` of `def:chain-fields`
(`Core/LayerLift.lean`).  The forms and data of the Core have values in `𝔤ᶜ`, and the adjoint is
formed for the pairings of these.  Our operators act on all matrices.  So this file proves that
`I_c` maps `𝔤ᶜ` to the forms with values in `𝔤ᶜ` at the complex configurations `e^{iX}U` of
`eq:base-setting-complex`, which the Core uses without comment; defines the adjoint on `𝔤ᶜ`; and
proves the step `I_c^*J = (H_c^*J₁)(c)` of `lem:cut-source`.

## Main definitions

* `CoreLean.SequenceOperators.HasLieValuedBondLift G L a`: `I_c` maps `𝔤ᶜ` to the forms with
  values in `𝔤ᶜ`, in the setting of the lift (`IsBondLiftSetting`), for `X` with values in `𝔤ᶜ`.
* `CoreLean.SequenceOperators.bondLiftAdjoint`: the adjoint `c ↦ I_c^*J`.

## Main statements

* `CoreLean.RelativeAverage.exists_faceLift_mem_lieC`: the lift `𝓛` of one bond, at a field with
  small plaquettes, preserves the values in `𝔤ᶜ`.
* `CoreLean.SequenceOperators.exists_hasLieValuedBondLift`: `HasLieValuedBondLift` holds for some
  `a > 0`.
* `CoreLean.SequenceOperators.pairForm1_bondLift`: `⟨J, I_c Z⟩ = ⟨I_c^*J, Z⟩` for `Z` in `𝔤ᶜ`.
* `CoreLean.SequenceOperators.bondLiftAdjoint_eq_of_eq_QseqStar`: `I_c^*J = ν(c)` for a form `J`
  which is `Q^*ν` in and between the blocks of `c`.
* `CoreLean.SequenceOperators.bondLiftAdjoint_eq_transpose_dirichletH0`: `I_c^*J = (H₀^*J₁)(c)`.

## Implementation notes

* **`𝔤ᶜ`.**  `𝓛 = 𝓛⁰(Q^{pl}𝓛⁰)⁻¹`, where `𝓛⁰` is made of the actions `Ad` of transports, which lie
  in the complexified group (upstream's `trans_moveC_mem_Gc`), and `Q^{pl}𝓛⁰ = Q𝓛⁰` preserves `𝔤ᶜ`
  because `Q` does (upstream's `rayAt_of_regular`).  An invertible endomorphism which preserves a
  subspace of finite dimension preserves it with its inverse.
* **The projection.**  `bondLiftAdjoint` is upstream's transpose, for the pairings on all matrices,
  followed by the projection onto `𝔤ᶜ`.  That is the adjoint of the Core.
* **No Lagrange multiplier.**  The Core writes `J₁ = Q^*λ` and concludes with `I_c^*Q^* = 1_c` and
  `H₀^*Q^* = I`.  Here the form `I_c Z - H₀1_cZ`, which has zero averages, is paired with `J₁`.
* **The support.**  `J₁` is the current on a support, and critical for the forms on this support
  only.  So `J₁` is asked to annihilate the forms on the bonds of a set `E` of sites, which contains
  the Dirichlet domain and the blocks of `c`; the form `I_c Z - H₀1_cZ` is one of these.

## References

* Core `def:chain-fields`, `eq:cut-source`, `lem:cut-source`, `prop:relative-average`(vi),
  `def:landau-operators`(ii).
-/

@[expose] public section

noncomputable section

namespace CoreLean

variable {N : ℕ}

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "GLN" => (Matrix (Fin N) (Fin N) ℂ)ˣ
local notation "logM" => fun W : (Matrix (Fin N) (Fin N) ℂ)ˣ ↦ LogM (W : Matrix (Fin N) (Fin N) ℂ)

open Lattices SeqDom SequenceIndex LatticePaths BlockPaths AxialReference RetainedGauge
  RelativeAverage RegularAverages BoxGeometry LatticeKappa AverageHolo
open scoped Matrix.Norms.L2Operator

namespace RelativeAverage

/-- **The lift `𝓛 = 𝓛⁰(Q^{pl}𝓛⁰)⁻¹` of one bond maps `𝔤ᶜ` to the forms with values in `𝔤ᶜ`** (Core,
`def:chain-fields`), at a field `V = e^{iA'}U`, where on the two blocks of the bond `U` is
`G`-valued with plaquettes at most `ε`, and `A'` has values in `𝔤ᶜ` and norm at most `ε`; `ε`
depends on `G` and `h` only.  The bound `4h + 4 ≤ n` is that of `exists_norm_faceMean_sub_le`. -/
theorem exists_faceLift_mem_lieC (G : GaugeGroup N) (hGc : IsClosed G.mats)
    (hle : G.carrier ≤ G.complexified) (h : ℕ) :
    ∃ ε > 0, ∀ {n : ℕ} [NeZero n] (V : Config N n) (A' : Form1 N n), 4 * h + 4 ≤ n →
      ∀ (y : Site n) (μ : Fin 4), (∀ ν z, BoxBond y h μ ν z → V ν z ∈ G.carrier) →
      (∀ μ' ν' z, PlaqIn (boxR y (loD h) (hiD h μ μ)) μ' ν' z →
        hs ((plaq V μ' ν' z : Matrix (Fin N) (Fin N) ℂ) - 1) ≤ ε) →
      (∀ ν z, BoxBond y h μ ν z → A' ν z ∈ G.lieC ∧ ‖A' ν z‖ ≤ ε) →
      ∀ Z ∈ G.lieC, ∀ ν z, faceLift (moveC V A') y μ h Z ν z ∈ G.lieC := by
  classical
  have hG := GaugeGroup.lieInput_of_isClosed hGc
  obtain ⟨ε₀, hε₀, h₀⟩ := exists_isUnit_faceMean N h
  obtain ⟨r, cB, hr, hcB, htrans⟩ := trans_moveC_mem_Gc G hGc hG
  choose c₁ hc₁ hgood using core_good (N := N) h
  choose c₂ hc₂ hquot using quotG_small (N := N) hr h
  choose c₃ hc₃ hray using rayAt_of_regular G hGc h
  have hne : (Finset.univ : Finset (Fin 4)).Nonempty := Finset.univ_nonempty
  set ε : ℝ := min (min ε₀ (cB / (8 * h + 1)))
    (Finset.univ.inf' hne fun μ ↦ min (c₁ μ) (min (c₂ μ) (c₃ μ)))
  have hε (μ : Fin 4) : ε ≤ min (c₁ μ) (min (c₂ μ) (c₃ μ)) :=
    (min_le_right _ _).trans (Finset.inf'_le _ (Finset.mem_univ μ))
  have hεu : ε ≤ ε₀ := (min_le_left _ _).trans (min_le_left _ _)
  have hεB : ε ≤ cB / (8 * h + 1) := (min_le_left _ _).trans (min_le_right _ _)
  have hε0 : 0 < ε := lt_min (lt_min hε₀ (by positivity)) ((Finset.lt_inf'_iff _).2 fun μ _ ↦
    lt_min (hc₁ μ) (lt_min (hc₂ μ) (hc₃ μ)))
  refine ⟨ε, hε0, fun {n} _ V A' hn y μ hV hP hA Z hZ ↦ ?_⟩
  have hS (T : Mat) : T ∈ G.lieC ↔ T ∈ GaugeGroup.lieCSubmodule hG :=
    (GaugeGroup.mem_lieCSubmodule hG).symm
  have hn2 : 4 * h + 2 ≤ n := by omega
  -- the two fields continued off the two blocks
  obtain ⟨W, hVW, hW, hPW⟩ := exists_config_eq_on_boxBond hn2 (p := (· ∈ G.carrier))
    G.carrier.one_mem hV hP
  let P (z : Site n) : Prop := Bm y h z ∨ Bp y h μ z
  set B := Form1.restrictOn P A'
  have hAB (ν z) (hz : BoxBond y h μ ν z) : A' ν z = B ν z :=
    (Form1.restrictOn_apply_of_mem (P := P) A' hz).symm
  have hB : ∀ ν z, B ν z ∈ G.lieC := Form1.ValuedIn.restrictOn_apply_mem (S := G.lieC)
    (fun ν z h0 h1 ↦ (hA ν z ⟨h0, h1⟩).1) ((hS 0).2 (Submodule.zero_mem _))
  have hBn (ν z) : ‖B ν z‖ ≤ ε :=
    Form1.norm_restrictOn_apply_le (P := P) hε0.le (fun b hb ↦ (hA b.1 b.2 hb).2) ν z
  have hBn' : ‖B‖ ≤ ε :=
    (pi_norm_le_iff_of_nonneg hε0.le).2 fun ν ↦ (pi_norm_le_iff_of_nonneg hε0.le).2 (hBn ν)
  rw [faceLift_congr (V' := moveC W B) hn2 fun ν z hz ↦ by
    simp only [moveC, hVW ν z hz, hAB ν z hz]]
  have h1 := (hε μ).trans (min_le_left _ _)
  have h2 := (hε μ).trans ((min_le_right _ _).trans (min_le_left _ _))
  have h3 := (hε μ).trans ((min_le_right _ _).trans (min_le_right _ _))
  have hWu : W.IsGaugeField := fun ν z ↦ G.unitary _ (hW ν z)
  obtain ⟨hg, hg', hl, -⟩ := hgood μ W hWu hn y ε ε hε0.le hε0.le h1 h1 hPW B
    fun ν z _ ↦ hBn ν z
  have hu := h₀ W B hn y μ (fun ν z _ ↦ hWu ν z)
    (fun μ' ν' z hz ↦ (hPW μ' ν' z hz).trans hεu) fun ν z _ ↦ (hBn ν z).trans hεu
  have ht (x : Pts h) : trans (moveC W B) y h x ∈ G.complexified := by
    refine htrans W hW y h x B hB ?_ (fun i ↦ ?_) hle
    · calc 8 * (h : ℝ) * ‖B‖ ≤ (8 * h + 1) * (cB / (8 * h + 1)) := by
            gcongr
            · linarith
            · exact hBn'.trans hεB
        _ = cB := by field_simp
    · have hx := hquot μ W hWu hn y ε hε0.le h2 hPW false x i
      rwa [show ofs y (endW h μ false) = y from ofs_zero y] at hx
  -- `𝓛⁰` and `Q^{pl}𝓛⁰` preserve `𝔤ᶜ`
  have hlift₀ (T : Mat) (hT : T ∈ G.lieC) (ν z) : faceLift₀ (moveC W B) y μ h T ν z ∈ G.lieC := by
    rw [faceLift₀_apply, hS]
    refine Submodule.sum_mem _ fun x _ ↦ ?_
    split_ifs
    · exact Submodule.smul_mem _ _ ((hS _).1
        (GaugeGroup.Ad_mem_lieC hG (G.complexified.inv_mem (ht x)) hT))
    · exact Submodule.zero_mem _
  have hrayAt : LocalLevels.RayAt G (moveC W B) y μ h :=
    hray μ W hW hn y ε ε hε0.le hε0.le h3 h3 hPW B hB (fun ν z _ ↦ hBn ν z) _ fun _ _ _ _ ↦ rfl
  have hmean (T : Mat) (hT : T ∈ G.lieC) : faceMean (moveC W B) y μ h T ∈ G.lieC := by
    have := (carriedByFace_faceLift₀ hn2 (moveC W B) y μ T).Qlin_eq_Qpl hn2 hg hg' hl
    exact this ▸ LocalLevels.Qlin_mem_at hG hrayAt (hlift₀ T hT)
  exact hlift₀ _ ((hS _).2 (Module.End.ringInverse_apply_mem hu
    (fun T hT ↦ (hS _).1 (hmean T ((hS T).2 hT))) ((hS Z).1 hZ)))

end RelativeAverage

namespace MultiscaleAverages

variable {h m k : ℕ} {G : GaugeGroup N}

/-- **The composite lift preserves the values in `𝔤ᶜ`**, where the lifts of the faces do, along a
family `P` of bonds of the levels which contains, with a bond, the bonds of the face between its
blocks. -/
theorem compLift_mem_lieC (hG : G.LieInput) {U : Config N (nn h m k 0)}
    {P : ∀ l, Fin 4 → Site (nn h m k l) → Prop} : ∀ {j : ℕ}, j ≤ k →
    (∀ l < j, ∀ κ y, P (l + 1) κ y → ∀ z, Bm (up h m k l y) h z →
      Bm (up h m k l (y + unit _ κ)) h (z + unit _ κ) → P l κ z) →
    (∀ l < j, ∀ κ y, P (l + 1) κ y → ∀ Z ∈ G.lieC, ∀ ν z,
      faceLift (Mpow h m k (fun _ ↦ True) logM U l) (up h m k l y) κ h Z ν z ∈ G.lieC) →
    ∀ {C : Form1 N (nn h m k j)}, (∀ κ y, C κ y ≠ 0 → P j κ y) → (∀ κ y, C κ y ∈ G.lieC) →
      ∀ κ z, compLift h m k U j C κ z ∈ G.lieC
  | 0, _, _, _, _, _, hC => hC
  | j + 1, hj, hP, hQ, C, hC, hCl => by
    refine compLift_mem_lieC hG (j := j) (by omega) (fun l hl ↦ hP l (by omega))
      (fun l hl ↦ hQ l (by omega)) (C := stepLift h m k j (Mpow h m k (fun _ ↦ True) logM U j) C)
      (fun κ y hy ↦ ?_) fun κ y ↦ ?_
    · obtain ⟨y', h0, hm, hp⟩ := exists_of_stepLift_apply_ne_zero (by omega) hy
      exact hP j (by omega) κ y' (hC κ y' h0) y hm hp
    · rw [stepLift_apply, Finset.sum_apply, Finset.sum_apply, ← GaugeGroup.mem_lieCSubmodule hG]
      refine Submodule.sum_mem _ fun κ' _ ↦ ?_
      rw [Finset.sum_apply, Finset.sum_apply]
      refine Submodule.sum_mem _ fun y' _ ↦ ?_
      by_cases h0 : C κ' y' = 0
      · rw [h0, map_zero]
        exact Submodule.zero_mem _
      · exact (GaugeGroup.mem_lieCSubmodule hG).2 (hQ j (by omega) κ' y' (hC κ' y' h0) _
          (hCl κ' y') κ y)

end MultiscaleAverages

namespace SequenceOperators

open MultiscaleAverages SequenceAverages RetainedUnit WalkLocal ConcretePairing PairConcrete
  BlockFormDirichlet RetainedVariational

variable [NeZero N] {G : GaugeGroup N}

/-- **The lift `I_c` maps `𝔤ᶜ` to the forms with values in `𝔤ᶜ`** in the setting of the lift, at a
fixed constant `a` (Core, `def:chain-fields`), for a form `X` with values in `𝔤ᶜ` on the bonds in
and between the blocks of `c`, as in `eq:base-setting-complex`.  At `X = 0` this is the real case.
-/
def HasLieValuedBondLift (G : GaugeGroup N) (L : ℕ) (a : ℝ) : Prop :=
  ∀ (S : SeqDom), S.L = L → ∀ (U : Config N (SequenceAverages.N0 S))
    (X : Form1 N (SequenceAverages.N0 S)) (c : LBond S), IsBondLiftSetting G a U X c →
      (∀ i x, S.ef x ∈ S.blocks c.1.1 c.1.2.1 c.1.2.2 →
        S.ef (x + unit _ i) ∈ S.blocks c.1.1 c.1.2.1 c.1.2.2 → X i x ∈ G.lieC) →
      ∀ Z ∈ G.lieC, ∀ i x, bondLift S (moveC U X) c Z i x ∈ G.lieC

omit [NeZero N] in
/-- The property at a constant gives it at the smaller ones. -/
theorem HasLieValuedBondLift.mono {L : ℕ} {a a' : ℝ} (h : HasLieValuedBondLift G L a)
    (ha : a' ≤ a) : HasLieValuedBondLift G L a' :=
  fun S hSL U X c hc ↦ h S hSL U X c (hc.mono ha)

/-- **The lift `I_c` maps `𝔤ᶜ` to the forms with values in `𝔤ᶜ`**, for `L ≥ 3` and a constant
`a > 0` which depends on `L` and `G` only.  The group is connected, as in the Core
(`def:group`), so that `G` lies in its complexification. -/
theorem exists_hasLieValuedBondLift [CompactSpace G.carrier] [ConnectedSpace G.carrier]
    {L : ℕ} (hL : 3 ≤ L) : ∃ a > 0, HasLieValuedBondLift G L a := by
  have hG := GaugeGroup.lieInput_of_isClosed G.isClosed_mats
  obtain ⟨h, hh, hLh⟩ : ∃ h, 1 ≤ h ∧ (L - 1) / 2 = h := ⟨_, by omega, rfl⟩
  obtain ⟨ε₁, hε₁, hlift⟩ := exists_faceLift_mem_lieC G G.isClosed_mats
    G.carrier_le_complexified h
  obtain ⟨ε, hε, hreg⟩ := exists_Mpow_moveC_eq_on_boxBond_lieC G G.isClosed_mats hh hε₁
  have hL0 : (0 : ℝ) < (L : ℝ) ^ 2 := pow_pos (Nat.cast_pos.2 (by omega)) 2
  have ha := div_pos hε hL0
  refine ⟨ε / (L : ℝ) ^ 2, ha, fun S hSL U X c hc hX Z hZ ↦ ?_⟩
  obtain rfl : hS S = h := by rw [hS, hSL, hLh]
  subst hSL
  have h0 : (0 : Mat) ∈ G.lieC := (GaugeGroup.mem_lieCSubmodule hG).1 (Submodule.zero_mem _)
  refine compLift_mem_lieC (P := IsFaceBond S c) hG c.2.1
    (fun l hl κ y hy z hz hz' ↦ hy.of_bm hl hz hz') (fun l hl κ y hy Z hZ ↦ ?_)
    (fun κ y hy ↦ isFaceBond_of_bondSingle_ne_zero (Z := Z) c hy) fun κ y ↦ ?_
  · have hlk : l < S.k := hl.trans_le c.2.1
    have hn (i : ℕ) (hi : i ≤ l) := four_h_le_nn S (hi.trans_lt hlk)
    obtain ⟨hp, A', hA'l, hA'⟩ := hreg hlk hn U hc.mem_carrier X κ y
      ((hy.plaqLeOnRegion ha.le hc hl).mono (by rw [div_mul_cancel₀ _ hL0.ne']))
      ((hy.normLeOnRegion ha.le hc hl).mono
        (mul_le_mul_of_nonneg_right (div_le_self hε.le (one_le_pow₀ (Nat.one_le_cast.2
          S.Lpos))) (by positivity)))
      fun ρ x r0 r1 ↦ hX ρ _ (hy.ef_img_mem_blocks hlk r0)
        (by rw [img_zero_add_unit]; exact hy.ef_img_mem_blocks hlk r1)
    rw [faceLift_congr (by have := hn l le_rfl; omega) fun ν z hz ↦ (hA' ν z hz).1]
    exact hlift _ A' (hn l le_rfl) _ κ
      (fun ν z _ ↦ RetainedRegionalRegularAverages.chartLevels_real G.isClosed_mats _ _ _ U
        hc.mem_carrier l ν z) hp (fun ν z hz ↦ ⟨hA'l ν z, (hA' ν z hz).2⟩) Z hZ
  · rw [bondSingle_apply, Pi.single_apply]
    split_ifs with hκ
    · rw [Pi.single_apply]
      split_ifs
      exacts [hZ, h0]
    · exact h0

/-! ### The adjoint -/

section Adjoint

variable {S : SeqDom} {U : Config N (SequenceAverages.N0 S)} (hG : G.LieInput)

/-- **The adjoint `I_c^*J`** of the lift (Core, `eq:cut-source`), as a function of the bond `c` of
the layers.  The Core's pairings are those of the functions with values in `𝔤ᶜ`, and an adjoint for
them has values in `𝔤ᶜ`.  The transpose of `bondLiftSum` is formed for the functions with values in
all matrices, hence the projection onto `𝔤ᶜ` (`pairForm1_bondLift`, `bondLiftAdjoint_mem_lieC`). -/
def bondLiftAdjoint (U : Config N (SequenceAverages.N0 S)) (J : Form1 N (SequenceAverages.N0 S)) :
    LBond S → Mat :=
  piFun hG (LBond S) (retainedNestedLayerTranspose (bondLiftSum S U) J)

omit [NeZero N] in
theorem bondLiftAdjoint_mem_lieC (J : Form1 N (SequenceAverages.N0 S)) (c : LBond S) :
    bondLiftAdjoint hG U J c ∈ G.lieC :=
  proj_mem hG _

omit [NeZero N] in
/-- **The adjoint on `𝔤ᶜ` is the projection of the transpose** for the pairings on all matrices. -/
theorem bondLiftAdjoint_apply (J : Form1 N (SequenceAverages.N0 S)) (c : LBond S) :
    bondLiftAdjoint hG U J c = piProj hG (retainedNestedLayerTranspose (bondLiftSum S U) J c) :=
  rfl

/-- **`I_c^*Q^*ν = ν(c)` for the adjoint on `𝔤ᶜ`** (Core, the proof of `lem:cut-source`), for `ν(c)`
in `𝔤ᶜ`: there the transpose of `transpose_bondLiftSum_apply_eq` has its value in `𝔤ᶜ`, and the
projection does nothing. -/
theorem bondLiftAdjoint_eq_of_eq_QseqStar {c : LBond S}
    (hc : ∀ Z, Qseq S (fun _ ↦ True) logM U (bondLift S U c Z) c = Z ∧
      ∀ c' ≠ c, Qseq S (fun _ ↦ True) logM U (bondLift S U c Z) c' = 0)
    {J : Form1 N (SequenceAverages.N0 S)} {ν : LBond S → Mat} (hν : ν c ∈ G.lieC)
    (hJ : ∀ i x, (S.ef x, i) ∈ S.Bc c.1.1 c.1.2.1 c.1.2.2 →
      J i x = QseqStar S (fun _ ↦ True) logM U ν i x) : bondLiftAdjoint hG U J c = ν c := by
  rw [bondLiftAdjoint_apply, transpose_bondLiftSum_apply_eq hc hJ,
    RelativeAverage.piProj_self hG hν]

/-- **`⟨I_c^*J, Z⟩ = ⟨J, I_c Z⟩` for `Z` in `𝔤ᶜ`**: `bondLiftAdjoint` is the adjoint for the
pairings of the functions with values in `𝔤ᶜ`. -/
theorem pairForm1_bondLift (J : Form1 N (SequenceAverages.N0 S)) (c : LBond S) {Z : Mat}
    (hZ : Z ∈ G.lieC) : pairForm1 (aC S) J (bondLift S U c Z) =
      ((c.ac ^ 4 : ℝ) : ℂ) * ntr (bondLiftAdjoint hG U J c * Z) := by
  classical
  rw [← bondLiftSum_single, ← transpose_spec (pairLB S N) (pairForm1 (aC S))
    (pairLB_nondegenerate S N), pairLB_single]
  change _ = _ * ntr (piProj hG _ * Z)
  rw [CriticalSequence.ntr_proj_symm, RelativeAverage.piProj_self hG hZ]
  rfl

/-- **`I_c^*J = (H₀^*J₁)(c)`** (Core, the proof of `lem:cut-source`:
`I_c^*J = I_c^*Q^*λ = λ(c) = (H₀^*J₁)(c)`), for a form `J` which is `J₁` in and between the blocks
of `c`.  The form `J₁` annihilates the forms with values in `𝔤ᶜ` and zero averages which vanish off
the bonds of a set `E` of sites.  The set contains the Dirichlet domain `Ω` and the blocks of `c`.
In the Core it is the support `𝒴`, on which `J₁` is the current of a critical configuration.  The
adjoint `λ` does not occur here: `I_c Z - H₀1_cZ` has zero averages and lives on the bonds of `E`.
-/
theorem bondLiftAdjoint_eq_transpose_dirichletH0 {Ω : Set (Tor (ellT S.L S.mT))}
    {J' : Form1 N (SequenceAverages.N0 S)} (hU : RetainedNestedDirichletPairData hG Ω U J')
    (hWide : S.IsWide Ω) (hRM : 2 * S.L ≤ S.R * S.L ^ S.mM) {J J₁ : Form1 N (SequenceAverages.N0 S)}
    {E : Set (Site (SequenceAverages.N0 S))} (hΩE : S.ef ⁻¹' Ω ⊆ E)
    (hJ₁ : ∀ A : Form1 N (SequenceAverages.N0 S), piF1 hG E A = A →
      Qseq S (fun _ ↦ True) logM U A = 0 → pairForm1 (aC S) J₁ A = 0) {c : LBond S}
    (hcE : S.ef ⁻¹' S.blocks c.1.1 c.1.2.1 c.1.2.2 ⊆ E) (hcΩ : c ∈ retainedLayerBonds S Ω)
    (hc : ∀ Z, Qseq S (fun _ ↦ True) logM U (bondLift S U c Z) c = Z ∧
      ∀ c' ≠ c, Qseq S (fun _ ↦ True) logM U (bondLift S U c Z) c' = 0)
    (hcG : ∀ Z ∈ G.lieC, ∀ i x, bondLift S U c Z i x ∈ G.lieC)
    (hJ : ∀ i x, (S.ef x, i) ∈ S.Bc c.1.1 c.1.2.1 c.1.2.2 → J i x = J₁ i x) :
    bondLiftAdjoint hG U J c = retainedNestedLayerTranspose (dirichletH0 hG Ω U) J₁ c := by
  classical
  have h (X : Mat) : ntr (bondLiftAdjoint hG U J c * X) =
      ntr (retainedNestedLayerTranspose (dirichletH0 hG Ω U) J₁ c * X) := by
    have hac : ((c.ac ^ 4 : ℝ) : ℂ) ≠ 0 :=
      Complex.ofReal_ne_zero.2 (pow_pos (LBond.ac_pos c) 4).ne'
    refine mul_left_cancel₀ hac ?_
    have hH := piF1_dirichletH0 hU.base hU.baseLayer hU.vectorAverage (Pi.single c X)
    have hPX : piProj hG X ∈ G.lieC := proj_mem hG X
    have hHE : piF1 hG E (dirichletH0 hG Ω U (Pi.single c X)) =
        dirichletH0 hG Ω U (Pi.single c X) := by
      rw [← hH]
      exact congrArg (fun T : Module.End ℂ (Form1 N _) ↦ T _) (piF1_nested hG hΩE).1
    -- `I_c πX - H₀1_cX` has zero averages and lives on the bonds of `E`
    have h0 := hJ₁ (bondLift S U c (piProj hG X) - dirichletH0 hG Ω U (Pi.single c X))
      (by
        rw [map_sub, hHE, RetainedVariational.piF1_eq_self_of_forall_notMem (hcG _ hPX)
          fun i x hx ↦ ?_]
        by_contra h0
        obtain ⟨-, h1, h2⟩ := bondLift_apply_ne_zero h0
        rw [← SFBounds.ef_add_unit] at h2
        exact hx ⟨hcE (.inl h1), hcE (.inr h2)⟩) <| by
      funext b
      rw [map_sub, Pi.sub_apply, Pi.zero_apply, sub_eq_zero]
      have hQH : Qseq S (fun _ ↦ True) logM U (dirichletH0 hG Ω U (Pi.single c X)) b =
          piProj hG ((Pi.single c X : LBond S → Mat) b) := by
        by_cases hb : b ∈ retainedLayerBonds S Ω
        · exact dirichletH0_averages hU.base hU.baseLayer hU.vectorAverage _ ⟨b, hb⟩
        · rw [retained_landau_Qseq_zero_off_layer hG Ω hRM
            (retained_landau_wide_domain_conditions Ω hWide).1 U _ hH b hb,
            Pi.single_eq_of_ne (by rintro rfl; exact hb hcΩ)]
          exact (congrFun (map_zero (piFun hG (LBond S))) b).symm
      rw [hQH]
      rcases eq_or_ne b c with rfl | hb
      · rw [(hc _).1, Pi.single_eq_same]
      · rw [(hc _).2 b hb, Pi.single_eq_of_ne hb]
        exact (congrFun (map_zero (piFun hG (LBond S))) b).symm
    rw [map_sub, sub_eq_zero] at h0
    have hP : bondLiftAdjoint hG U J c = piProj hG (bondLiftAdjoint hG U J c) :=
      (RelativeAverage.piProj_self hG (bondLiftAdjoint_mem_lieC hG J c)).symm
    rw [← pairLB_single (retainedNestedLayerTranspose _ _), retainedNestedLayerTranspose,
      transpose_spec, ← h0, ← pairForm1_bondLift_congr _ hJ, pairForm1_bondLift hG J c hPX, hP,
      CriticalSequence.ntr_proj_symm, ← hP]
  exact WalkFamilies.eq_of_ntr_mul fun Z ↦ by rw [ntr_mul_comm Z, ntr_mul_comm Z, h]

end Adjoint

end SequenceOperators

end CoreLean
