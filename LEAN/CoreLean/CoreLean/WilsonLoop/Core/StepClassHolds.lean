module

public import CoreLean.WilsonLoop.Core.StepClass
public import CoreLean.WilsonLoop.Core.MinimiserRoots
public import CoreLean.PairSpaceGauge
public import CoreLean.WilsonLoop.Core.PairSpaceConj
public import CoreLean.WilsonLoop.Core.PairSpaceEquality
public import CoreLean.WilsonLoop.Core.CollectedConstants
public import CoreLean.WilsonLoop.Core.SmallSystems

@[expose] public section

/-!
# The Class of the Pairs of the Constructions for Small Radii

* `trivialData_mem_orbitOver`: the trivial pair is a pair of the constructions, if the trivial pair on the torus is a root.
* `exists_hasClass`: a frame of the step has the properties of its class (`StepFrame.HasClass`) if the radii `ᾱ₀`, `ᾱ₁` of the spaces of the regular terms are small, the radii of the collection are those of the constructions, and the sum of the collected terms is small.
* `forSmall_collectedConst`: the sum of the constants of the families collected at one scale is at most `½E^c_{n+1}`.
-/

open Set Filter

open scoped Classical Matrix Matrix.Norms.L2Operator Topology

noncomputable section

namespace CoreLean.WilsonLoop

open RetainedUnit Lattices SeqDom SequenceAverages SequenceIndex RetainedGauge RetainedVariational MultiscaleAverages RetainedSmallField PairConcrete

variable {N : ℕ} [NeZero N]

section Trivial

variable {S : SeqDom} {G : GaugeGroup N} {hG : G.LieInput} {Q : PairSetting hG S} {ρ : StepRadii} {r₀ r₁ c : ℝ} {𝓡 𝓡₀ : Set (Root S N)} {m k : ℕ} {α₀ α₁ : ℝ}

/-- **The trivial pair is a pair of the constructions** on every set, if the trivial pair on the torus is a root. -/
theorem trivialData_mem_orbitOver (hComplex : G.carrier ≤ G.complexified) (hn : IsDerivedNumbers S N ρ r₀ r₁ c m α₀ α₁) {rt : Root S N} (hrt : rt ∈ 𝓡₀) (hP : rt.P = trivialData hG k Set.univ) (hrW : rt.W = 1)
    (hm : m ≤ k) (X : Set (Tor (ellT S.L S.mT))) {A' : XBonds S X → Matrix (Fin N) (Fin N) ℂ}
    (hrep : PairSpaceRep Q m X α₀ α₁ α₀ (restrictPair S X (fun _ _ => 1) (current (aC S) hG (fun _ _ => 1))) (restrictSupport S (fineSet S X) (fun _ _ => 1)) A') :
    (restrictPair S X (fun _ _ => 1) (current (aC S) hG (fun _ _ => 1)), restrictSupport S (fineSet S X) (fun _ _ => 1)) ∈ orbitOver Q ρ r₀ r₁ c 𝓡 𝓡₀ m α₀ α₁ X := by
  obtain ⟨P, W, R, WR⟩ := rt
  obtain rfl : P = trivialData hG k Set.univ := hP
  obtain ⟨F, -, hF⟩ := exists_joined_of_real (Q := Q) (ρ := ρ) (c := c) (𝓡 := 𝓡) hComplex hn.valid hn.scale hn.torus hrt (Ω := fun _ => Set.univ)
    ⟨hm, rfl, fun _ _ => subset_rfl, fun _ _ => subset_rfl, subset_univ X⟩ (fun _ _ _ _ => mem_univ _) ⟨rfl, fun _ _ _ _ _ _ => mem_univ _⟩ (fun _ _ => G.carrier.one_mem) rfl hrW
    (fun μ x => current_mem_lie hG (a0 S) (fun _ _ => G.carrier.one_mem) μ x)
    (isLayerRegular_one hn.valid.one_le_Kreg (fun l => mul_nonneg (by norm_num) (hn.valid.reg_nonneg l)) rfl)
    (layerGauges_trivial (zero_le_one.trans Q.one_le_Br) fun _ => mul_nonneg (le_trans (by norm_num) hn.valid.half_le) (hn.valid.ρ₀_nonneg 0)) hrep hn.α₀_le hn.α₁_le
  exact derivedOver_subset_orbitOver ⟨_, F, hF, rfl, fun _ _ => rfl, rfl, _, hrep⟩

end Trivial

/-- The conjugation of the pairs and the transport to the lattice of the reference sequence commute. -/
theorem conjPair_pairOnEquiv {S : SeqDom} {n : ℕ} [NeZero n] {h : n = SequenceAverages.N0 S} {X : Finset (Site n)} {X' : Set (Tor (ellT S.L S.mT))} (hX : fineSet S X' = Site.cast h '' (X : Set (Site n))) (q : PairOn N X) :
    conjPair (pairOnEquiv hX q) = pairOnEquiv hX q.conj :=
  Prod.ext (funext fun b => by rw [pairOnEquiv_apply_fst]; exact (congrArg ConjAlgebra.conjU (pairOnEquiv_apply_fst hX q b)))
    (funext fun b => by rw [pairOnEquiv_apply_snd]; exact (congrArg Matrix.conjTranspose (pairOnEquiv_apply_snd hX q b)))

open Finset in
/-- **The sum of the constants of the families collected at one scale** is at most `½E^c_{n+1}` for small couplings. -/
theorem forSmall_collectedConst (D : ThresholdData) (hq₀ : 0 ≤ D.q₀) (hq₁ : 0 ≤ D.q₁) {f cρ κ κ₀ E₀c : ℝ} (hf : 0 < f) (hcρ : 0 < cρ) (hκ₀ : 4 ≤ κ₀) : ForSmall D fun s C =>
    ∀ {c : CollectionRadii}, (∀ i ≤ C.k, c.ρ₀ i = s.α₀ i / f) → (∀ i ≤ C.k, c.ρ₁ i = s.α₁ i / f) → (∀ i ≤ C.k, c.ρ₂ i = cρ * c.ρ₀ i) →
      2 ^ 11 * (2 ^ (6 * 2 ^ 10) + 1) * Real.exp (24 * κ) * c.depthConstant D C f cρ ^ 4 ≤ E₀c → ∀ n, n + 1 ≤ C.k →
        (∑ j : Fin n, if (j + 1 : ℕ) + c.depth C (j + 1) = n + 1 then collectedConst C κ (c.depth C) (fun j => s.ĝ j ^ κ₀) (j + 1) else 0) ≤ E₀c * s.ĝ (n + 1) ^ (κ₀ - 4) / 2 := by
  refine ⟨Real.exp (-(D.r + 1)), Real.exp_pos _, Real.exp_lt_one_iff.2 (by linarith only [D.two_le_r]), fun γ hγ hγ5 s C hs c hρ₀ hρ₁ hρ₂ hE n hk => ?_⟩
  have hγ1 : γ < 1 := hγ5.trans_lt (Real.exp_lt_one_iff.2 (by linarith only [D.two_le_r]))
  have hγr : 2 * D.r / Real.log C.L ≤ logInv γ := by
    have h1 := Real.log_le_log hγ hγ5
    rw [Real.log_exp] at h1
    have h2 : 2 * D.r / Real.log C.L ≤ 2 * D.r := div_le_self (by linarith only [D.two_le_r]) (one_le_log_L C)
    rw [logInv_eq]
    linarith only [h1, h2]
  have hα : ∀ (Cα q : ℝ), 0 < Cα → 0 ≤ q → ∀ i g, i < g → g ≤ C.k → Cα * s.ĝ g * logInv (s.ĝ g) ^ q / f ≤
      (1 + D.β₀) * Real.sqrt ((g : ℝ) - i) * (Cα * s.ĝ i * logInv (s.ĝ i) ^ q / f) := fun Cα q hCα hq i g hig hg => by
    rw [← mul_div_assoc]
    exact div_le_div_of_nonneg_right (hs.radius_le hγ1 hCα.le hq hig hg) hf.le
  have r0 : ∀ i g, i < g → g ≤ C.k → c.ρ₀ g ≤ (1 + D.β₀) * Real.sqrt ((g : ℝ) - i) * c.ρ₀ i := fun i g hig hg => by
    rw [hρ₀ g hg, hρ₀ i (hig.le.trans hg), hs.α₀_eq g hg, hs.α₀_eq i (hig.le.trans hg)]
    exact hα D.Cα₀ D.q₀ D.Cα₀_pos hq₀ i g hig hg
  have r1 : ∀ i g, i < g → g ≤ C.k → c.ρ₁ g ≤ (1 + D.β₀) * Real.sqrt ((g : ℝ) - i) * c.ρ₁ i := fun i g hig hg => by
    rw [hρ₁ g hg, hρ₁ i (hig.le.trans hg), hs.α₁_eq g hg, hs.α₁_eq i (hig.le.trans hg)]
    exact hα D.Cα₁ D.q₁ D.Cα₁_pos hq₁ i g hig hg
  have r2 : ∀ i g, i < g → g ≤ C.k → c.ρ₂ g ≤ (1 + D.β₀) * Real.sqrt ((g : ℝ) - i) * c.ρ₂ i := fun i g hig hg => by
    rw [hρ₂ g hg, hρ₂ i (hig.le.trans hg)]
    exact (mul_le_mul_of_nonneg_left (r0 i g hig hg) hcρ.le).trans_eq (by ring)
  have h1 := sum_collectedConst_le (R := c) hs hγr (hγ5.trans (Real.exp_le_exp.2 (by linarith only [D.two_le_r]))) hq₀ hq₁ hf hcρ r0 r1 r2 (m := n + 1) hk (fun j hj => hρ₀ j (hj.trans hk))
    (fun j hj => hρ₁ j (hj.trans hk)) (fun j hj => hρ₂ j (hj.trans hk)) hκ₀ hE (ϱ := fun j => s.ĝ j ^ κ₀) fun j _ => le_rfl
  refine le_trans (le_of_eq (Eq.symm ?_)) h1
  rw [Finset.sum_coe_sort ((range (n + 1)).filter fun j => 1 ≤ j ∧ j + c.depth C j = n + 1) (fun j => collectedConst C κ (c.depth C) (fun j => s.ĝ j ^ κ₀) j), sum_filter, sum_range_succ',
    Fin.sum_univ_eq_sum_range (fun j => if (j + 1) + c.depth C (j + 1) = n + 1 then collectedConst C κ (c.depth C) (fun j => s.ĝ j ^ κ₀) (j + 1) else 0),
    ite_eq_right (fun h => absurd h.1 (by omega)), add_zero]
  exact sum_congr rfl fun j _ => by simp only [Nat.le_add_left, true_and]

variable {G : GaugeGroup N} [CompactSpace G.carrier]

/-- **The conditions on the numbers of a frame** under which it has the properties of its class: the radii of the constructions are valid, the radii of the collection are the same, and the collected terms
are small. -/
structure ClassNums {C : CubeSystem} (Φ : StepFrame C G) : Prop where
  le_L : 28 ≤ C.L
  one_le_eM : 1 ≤ C.eM
  size : 20 * C.M * C.L ^ C.k < C.size
  valid : Φ.ρ.IsValid N C.L
  valid_const : (Φ.ρ.const Φ.r₀ Φ.r₁ Φ.cD).IsValid N C.L
  ᾱ₀_pos : 0 < Φ.c.ᾱ₀
  ᾱ₁_pos : 0 < Φ.c.ᾱ₁
  ᾱ₀_le : Φ.c.ᾱ₀ ≤ Φ.r₀ / (4 * Φ.ρ.CJ)
  ᾱ₁_le : Φ.c.ᾱ₁ ≤ Φ.r₁ / 4
  min_le : min Φ.c.ᾱ₀ Φ.c.ᾱ₁ ≤ Φ.cD * Φ.r₀
  cD_nonneg : 0 ≤ Φ.cD
  exp_le : Real.exp (20 * C.L * C.M * Φ.Pd.Br * Φ.c.ᾱ₀) - 1 ≤ Φ.c.r
  mono₀ : Monotone Φ.ρ.ρ₀
  mono₁ : Monotone Φ.ρ.ρ₁
  third₀ : ∀ i ≤ C.k, 4 * Φ.ρ.ρ₀ i ≤ Φ.r₀
  third₁ : ∀ i ≤ C.k, 4 * Φ.ρ.ρ₁ i ≤ Φ.r₁
  -- the radii of the collection
  ρbar₀_eq : Φ.c.collection.ρbar₀ = Φ.r₀
  ρbar₁_eq : Φ.c.collection.ρbar₁ = Φ.r₁
  ρbar₂_eq : Φ.c.collection.ρbar₂ = Φ.cD * Φ.r₀
  coll₀ : ∀ j, Φ.c.collection.θ * Φ.c.collection.ρ₀ j = Φ.ρ.θ * Φ.ρ.ρ₀ j
  coll₁ : ∀ j, Φ.c.collection.θ * Φ.c.collection.ρ₁ j = Φ.ρ.θ * Φ.ρ.ρ₁ j
  coll₂ : ∀ j, Φ.c.collection.ρ₂ j = Φ.ρ.ρ₂ j
  -- the roots, the spaces, and the collected terms
  rootClass : ∃ 𝓒, IsRootClass Φ.Q₀ Φ.ρ Φ.roots 𝓒
  pairs_eq : ∀ j Y a₀ a₁, Φ.Sp.pairs j Y a₀ a₁ = pairSpace Φ.Pd j Y a₀ a₁ a₀
  derivedOver_eq : ∀ j hj, Φ.Sp.derivedOver j hj = torusOver Φ.D₀ hj (orbitOver Φ.Q₀ Φ.ρ Φ.r₀ Φ.r₁ Φ.cD Φ.roots Φ.roots j Φ.c.ᾱ₀ Φ.c.ᾱ₁)
  rate : 2 * (2 ^ 9 * (6 * Real.log 2 + 1)) + 1 ≤ 17 / 20 * Φ.c.κ
  ϱ_nonneg : ∀ j, 0 ≤ Φ.c.ϱ j
  collected_le : ∀ n, n + 1 ≤ C.k →
    (∑ j : Fin n, if (j + 1 : ℕ) + Φ.c.collection.depth C (j + 1) = n + 1 then collectedConst C Φ.c.κ (Φ.c.collection.depth C) Φ.c.ϱ (j + 1) else 0) ≤ Φ.c.Ec (n + 1) / 2

/-- **A frame of the step has the properties of its class** if the radii `ᾱ₀`, `ᾱ₁` are small. -/
theorem exists_hasClass (hG : G.LieInput) (hconn : IsConnected (G.carrier : Set (Matrix (Fin N) (Fin N) ℂ)ˣ)) (R₀ : SeqDom) (P₀ : DerivedConstants hG R₀.L) (hP₀ : P₀.Good) {h : ℕ} (hLh : R₀.L = 2 * h + 1)
    (hh : 1 ≤ h) (hpg : PairGridGood G hG G.isClosed_mats hconn h hh P₀) :
    ∃ c : ℝ, 0 < c ∧ ∀ {C : CubeSystem} (Φ : StepFrame C G), C.L = R₀.L → Φ.Pd.setting.pair.P.SameNumbers P₀ → Φ.Q₀.P.ϱ ≤ Φ.Q₀.layer.ϱb → 2 * (27 + C.L) * C.L ^ Φ.Q₀.mc ≤ C.L ^ C.eM →
      (C.L : ℝ) ^ 2 * Φ.c.ᾱ₀ ≤ c → (C.L : ℝ) * Φ.c.ᾱ₁ ≤ c → ClassNums Φ → Φ.HasClass := by
  obtain ⟨c₁, hc₁, H₁⟩ := pairSpaceRep_gauge G hG G.isClosed_mats hconn R₀ P₀ hP₀
  obtain ⟨c₂, hc₂, H₂⟩ := pairSpaceRep_conj G hG G.isClosed_mats hconn R₀ P₀ hP₀
  obtain ⟨c₃, hc₃, H₃⟩ := exists_pairOnEquiv_mem_pairSpace G hG G.isClosed_mats hconn R₀ P₀ hP₀ hLh hh hpg
  obtain ⟨c₄, hc₄, H₄⟩ := exists_mem_pairSpace_of_upstream G hG G.isClosed_mats hconn R₀ P₀ hP₀ hLh hh hpg
  refine ⟨min (min c₁ c₂) (min c₃ c₄), lt_min (lt_min hc₁ hc₂) (lt_min hc₃ hc₄), fun {C} Φ hL hSame hϱ hMc hα₀ hα₁ hN => ?_⟩
  obtain ⟨⟨a₁, a₂⟩, a₃, a₄⟩ := (le_min_iff.1 hα₀).imp le_min_iff.1 le_min_iff.1
  obtain ⟨⟨b₁, b₂⟩, b₃, b₄⟩ := (le_min_iff.1 hα₁).imp le_min_iff.1 le_min_iff.1
  have h0 := hN.ᾱ₀_pos
  have h1 := hN.ᾱ₁_pos
  have hcx : G.carrier ≤ G.complexified := AverageHolo.carrier_le_complexified G G.isClosed_mats hconn
  have hnum : ∀ j ≤ C.k, IsDerivedNumbers Φ.D₀.toSeqDom N Φ.ρ Φ.r₀ Φ.r₁ Φ.cD j Φ.c.ᾱ₀ Φ.c.ᾱ₁ := fun j hj =>
    { le_L := hN.le_L, one_le_mM := hN.one_le_eM, valid := hN.valid_const, scale := hj, α₀_le := hN.ᾱ₀_le, α₁_le := hN.ᾱ₁_le, min_le := hN.min_le
      torus := by
        rw [← Φ.D₀.size_eq_N0]
        have h2 : C.L ^ j ≤ C.L ^ C.k := Nat.pow_le_pow_right C.L_pos hj
        have h3 : 1 ≤ C.L ^ C.k := Nat.one_le_pow _ _ C.L_pos
        have h4 : 1 * C.L ^ C.k ≤ C.M * C.L ^ C.k := Nat.mul_le_mul_right _ (Nat.one_le_pow _ _ C.L_pos)
        show 4 * (C.L ^ j + 2) < C.size
        have h5 : 20 * C.M * C.L ^ C.k = 20 * (C.M * C.L ^ C.k) := mul_assoc _ _ _
        have h6 := hN.size
        omega }
  have hroot : ∀ k', k' ≤ C.k → trivialRoot Φ.D₀.toSeqDom N k' ∈ Φ.roots := fun k' hk' => trivialRoot_mem_stepRoots _ Φ.c.hG hk'
  have hP : (trivialRoot Φ.D₀.toSeqDom N C.k).P = trivialData Φ.c.hG C.k Set.univ := by
    show (⟨C.k, fun _ => Set.univ, Set.univ, 1, 0, 1⟩ : PairData Φ.D₀.toSeqDom N) = ⟨C.k, fun _ => Set.univ, Set.univ, 1, current (aC Φ.D₀.toSeqDom) Φ.c.hG 1, 1⟩
    rw [current_one]
  have hrep := fun (j : ℕ) X => trivial_pairSpaceRep G Φ.c.hG G.isClosed_mats hconn R₀ P₀ hP₀ Φ.D₀.toSeqDom Φ.Q₀ hL hSame hϱ hMc j X Φ.c.ᾱ₀ Φ.c.ᾱ₁ h0.le h1.le
  have hconj : ∀ j X q U A', PairSpaceRep Φ.Q₀ j X Φ.c.ᾱ₀ Φ.c.ᾱ₁ Φ.c.ᾱ₀ q U A' → ∃ A'', PairSpaceRep Φ.Q₀ j X Φ.c.ᾱ₀ Φ.c.ᾱ₁ Φ.c.ᾱ₀ (conjPair q) U A'' := fun j X q U A' h =>
    ⟨_, H₂ Φ.D₀.toSeqDom Φ.Q₀ hL hSame hϱ hMc h0.le h1 a₂ b₂ h⟩
  have hreg : ∀ j hj X, Φ.Sp.regularPairs Φ.c j hj X = pairSpace Φ.Pd j ((C.pi j hj).unionSites X) Φ.c.ᾱ₀ Φ.c.ᾱ₁ Φ.c.ᾱ₀ := fun j hj X => hN.pairs_eq _ _ _ _
  have hmem : ∀ j (Y : Finset (Site C.size)), ∀ q ∈ pairSpace Φ.Pd j Y Φ.c.ᾱ₀ Φ.c.ᾱ₁ Φ.c.ᾱ₀, pairOnEquiv (Φ.D₀.ef_preimage_toTorus Y) q ∈ pairSpace₂ Φ.Q₀ j (C.toTorus Y) Φ.c.ᾱ₀ Φ.c.ᾱ₁ := fun j Y q hq =>
    H₃ Φ.Pd Φ.D₀ hL hSame hMc h0.le h1 h0.le a₃ b₃ q hq
  exact
    { complex := hcx, le_L := hN.le_L, valid := hN.valid, numbers := hnum
      repGauge := fun j hj X q U A' h w hw => ⟨_, H₁ Φ.D₀.toSeqDom Φ.Q₀ hL hSame hϱ hMc hj h0.le h1 a₁ b₁ h w hw⟩
      trivial := fun j hj X => isMoveBase_trivial G Φ.c.hG G.isClosed_mats hconn R₀ P₀ hP₀ (S := Φ.D₀.toSeqDom) hL hSame hϱ hMc (hnum j hj) h0.le h1.le (hroot C.k le_rfl) hP rfl hj X
      trivial_over := fun j hj X => trivialData_mem_orbitOver hcx (hnum j hj) (hroot C.k le_rfl) hP rfl hj X (hrep j X)
      trivial_rep := fun j _ X => ⟨_, _, hrep j X⟩
      rootClass := hN.rootClass
      two_le_depth := fun j _ _ => CollectionRadii.two_le_depth j
      deep := fun j _ _ => by
        have hd := CollectionRadii.isDepth_depth (R := Φ.c.collection) (C := C) j
        have h2 := hd.ρbar₀_le
        have h3 := hd.ρbar₁_le
        have h4 := hd.ρbar₂_le
        rw [hN.ρbar₀_eq, hN.coll₀, inv_mul_eq_div] at h2
        rw [hN.ρbar₁_eq, hN.coll₁, inv_mul_eq_div] at h3
        rw [hN.ρbar₂_eq, hN.coll₂, inv_mul_eq_div] at h4
        exact ⟨CollectionRadii.one_le_depth j, hN.valid_const.ρ₀_nonneg 0, hN.valid_const.ρ₁_nonneg 0, hN.cD_nonneg, hN.mono₀, hN.mono₁, h2, h3, h4⟩
      r_dvd := fun j hj hd _ => by
        rw [CubeSystem.r_side, CubeSystem.pi_side, CubeSystem.R, mul_assoc, ← pow_add]
        exact mul_dvd_mul_left _ (pow_dvd_pow _ (by have := CollectionRadii.eM_add_eR_le_depth (R := Φ.c.collection) (C := C) j; omega))
      third₀ := hN.third₀, third₁ := hN.third₁
      rep_conj := fun j _ => hconj j
      regular_mem := fun j hj X q hq => hmem j _ q (by rwa [hreg] at hq)
      regular_of_mem := fun j hj X q hq => by
        rw [hreg]
        have h2 := H₄ Φ.Pd Φ.D₀ hL hSame hMc h0.le h1 a₄ b₄ Φ.c.hr hN.exp_le _ hq
        rwa [Equiv.symm_apply_apply] at h2
      regular_conj := fun j hj X q hq => by
        rw [hreg] at hq ⊢
        obtain ⟨U, A', hr⟩ := hmem j _ q hq
        obtain ⟨A'', hr'⟩ := hconj j _ _ U A' hr
        have h2 := H₄ Φ.Pd Φ.D₀ hL hSame hMc h0.le h1 a₄ b₄ Φ.c.hr hN.exp_le _ ⟨U, A'', hr'⟩
        have h3 := (Equiv.symm_apply_eq (pairOnEquiv (Φ.D₀.ef_preimage_toTorus ((C.pi j hj).unionSites X)))).2 (conjPair_pairOnEquiv (S := Φ.D₀.toSeqDom) (Φ.D₀.ef_preimage_toTorus ((C.pi j hj).unionSites X)) q)
        rw [← h3]
        exact h2
      derivedOver_eq := hN.derivedOver_eq, rate := hN.rate, ϱ_nonneg := hN.ϱ_nonneg, collected_le := hN.collected_le }

end CoreLean.WilsonLoop

end
