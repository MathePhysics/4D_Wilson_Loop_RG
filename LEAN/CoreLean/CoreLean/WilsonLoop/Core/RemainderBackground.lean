module

public import CoreLean.WilsonLoop.Core.ComponentRemainder
public import CoreLean.WilsonLoop.Core.UncutPair
public import CoreLean.WilsonLoop.Core.OuterReality

@[expose] public section

/-!
# The remainder of the Gaussian weight at the background

Core (`BALABAN_CORE.tex`) `lem:component-weight`(iv), (v): at a gauge field `U` in the axial gauge, with `A' = 0`, the transports `τ_x(U)`, the forms `ℋ_ι`, and the
gauge transformations `w_ι` are trivial, so that the potentials of the uncut walks are those of the configurations `U_ι(U)`, and the terms `ℜ(X)` add up to `ℜ(A)`.

* `DomainSeq.exists_cStepTransport_eq_one`: the transports of a gauge field in the axial gauge.
* `pairRemainder_background`: the quadruple of the pair with `A' = 0`, `K = 0`, `ψ = 0`, `p = J(U)` is that of `U`.
* `exists_uncutPot_background`: the potentials of the uncut walks at `A' = 0`.
* `MinimiserConstants.exists_sum_remainderTerm`: `ℜ(A) = Σ_X ℜ(X)`.
-/

open Set
open scoped Matrix Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean.WalkFamilies

section Vanishing

open Lattices SeqDom SequenceAverages SequenceIndex WalkBridge WalkLocal PartitionUnity MultiscaleAverages
  RetainedGauge RetainedUnit SequenceOperators CompressedInverse ConcretePairing RetainedSmallField
open CoreLean.WilsonLoop CoreLean.WilsonLoop.Cubes CoreLean.WilsonLoop.CubeGrid

variable {N : ℕ} [NeZero N]

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ

set_option hygiene false in
local notation "TT" => walkSeq S n mw hmw hC

namespace ActStep

variable {G : GaugeGroup N} {hG : G.LieInput} {rM : ℝ} {F : ActNums} {S : SeqDom} {n : ℕ} {hj : n + 1 ≤ S.k}
  {mw : ℕ} {hmw : mw ≤ (oldSeq S n).mM} {hC : RetainedBaseCells (oldSeq S n) mw} {γ CD : ℝ}
  {ΩD : Set (Tor (ellT S.L S.mT))} [Fact (S.IsWide ΩD)] (A : ActStep hG rM F hj hmw hC ΩD γ CD) {Sb : Set (Bd S n)} {κc : Type*} {comp : LBond (TT) → κc}
  {Yc : κc → Set (Site (SequenceAverages.N0 (TT)))} {Y : Finset A.cubes.Idx} {Φ : Quad (TT) N} {f : LBond (TT) → Matrix (Fin N) (Fin N) ℂ}

/-- **The potentials of the cut walks vanish** at a domain at whose bonds the outer field vanishes. -/
theorem cutPot_eq_zero (hγr : 0 ≤ F.γr) (hSb : Sb ⊆ bStarO S n) (hΦ : A.AdmOn Y Φ) (hf : ∀ c, cm c ∈ cubeSet A.cubes Y → f c = 0) :
    A.cutPot Sb comp Yc Y Φ f = 0 := by
  rw [A.cutPot_congr comp Yc hγr hSb hΦ (Quad.EqOn.refl Φ _) (f' := 0) fun c hc => hf c hc.1]
  unfold cutPot linPair
  simp [ntr]

/-- **The potentials of the uncut walks vanish** at a domain at whose bonds the outer field vanishes. -/
theorem uncutPot_eq_zero (hγr : 0 ≤ F.γr) (hSb : Sb ⊆ bStarO S n) (hΦ : A.AdmOn Y Φ) {Ψ : A.outerI Sb → Quad (TT) N}
    {u : A.outerI Sb → Site (SequenceAverages.N0 (TT)) → (Matrix (Fin N) (Fin N) ℂ)ˣ}
    (h : ∀ ι X, (A.outerω Sb ι).dom A.cubes (S.L ^ n) = Y → (A.outerω Sb ι).X ⊆ Yc X →
      Admissible A.hD F.RW (F.dom G γ (T := TT) n (hM := A.hM) (hR := A.hR)) (A.outerω Sb ι).X (Ψ ι))
    (hf : ∀ c, cm c ∈ cubeSet A.cubes Y → f c = 0) : A.uncutPot Sb comp Yc Y Φ Ψ u f = 0 := by
  obtain ⟨b, hb⟩ := A.outer_family hγr hSb
  rw [A.uncutPot_congr hb (hΦ.mono A.uncutSet_subset) h (Quad.EqOn.refl Φ _) (fun ι _ _ _ => Quad.EqOn.refl (Ψ ι) _) (fun _ _ _ _ _ _ => rfl) (f' := 0) fun c hc => hf c (A.uncutSet_subset hc)]
  unfold uncutPot linPair
  simp [ntr]

end ActStep

end Vanishing

end CoreLean.WalkFamilies

namespace CoreLean

namespace WilsonLoop

open Lattices Blocks SeqDom SequenceAverages WalkBridge WalkLocal WalkFamilies RetainedUnit RetainedSmallField PairConcrete CubeGrid MultiscaleAverages DomainSeq

variable {N : ℕ} [NeZero N]

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "GLN" => (Matrix (Fin N) (Fin N) ℂ)ˣ

variable {G : GaugeGroup N} [CompactSpace G.carrier] {r : ℝ}

/-- **The transports of a gauge field in the axial gauge are trivial**: the bound of `exists_cStepTransport_moved` at `X = 0`, for every `t > 0`. -/
theorem DomainSeq.exists_cStepTransport_eq_one (hG : G.LieInput) (hcx : G.carrier ≤ G.complexified) (hr : G.IsLogRadius r) (L : ℕ) :
    ∃ c : ℝ, 0 < c ∧ ∀ {S : Scales}, S.L = L → 2 ≤ S.mT → ∀ {e : ℕ} {he : e ≤ S.mT} {R : ℕ} (D : DomainSeq S e he R) (P : BoundaryNumbers G S e R),
      P.r = r → P.𝔱 = TransportRule.mean S P.hr P.hG → ∀ {n : ℕ} (hn : n + 1 ≤ S.k) {F : GField G S.size} {W : Finset (Site S.size)} {a : ℝ}, 0 ≤ a → a ≤ c →
      (∀ y ν σ, plaqCorners y ν σ ⊆ W → (plaqDev F (y, ν, σ) : ℝ) ≤ a * (S.spacing 0 / S.spacing n) ^ 2) →
    ∀ x : Site S.size, (∀ y, dinf x y ≤ 2 * S.L ^ (n + 1) → y ∈ W) → (x ∈ D.Ω (n + 1) → P.𝔱.chainStep P.hr F n x = 1) →
      D.cStepTransport n hn (F.cast S.size_eq_nn).toConfig x = 1 := by
  obtain ⟨c, K, hc, hK, H⟩ := exists_cStepTransport_moved (N := N) hG hcx hr L
  refine ⟨c, hc, ?_⟩
  intro S hSL hmT e he R D P hPr hPt n hn F W a ha hac hP x hW hax
  have h1 : ∀ t : ℝ, 0 < t → t ≤ c → ‖((D.cStepTransport n hn (F.cast _).toConfig x : GLN) : Mat) - 1‖ ≤ K * t := fun t ht htc => by
    have h2 := (H hSL hmT D P hPr hPt hn ha hac hP x hW hax 0 (fun _ _ => (GaugeGroup.lieCSubmodule hG).zero_mem) t ht htc
      (by rw [norm_zero]; exact mul_pos ht (inv_pos.2 (pow_pos (by exact_mod_cast Scales.L_pos _) _)))).2.1
    rwa [AverageHolo.moveC_zero] at h2
  refine Units.ext (sub_eq_zero.1 (norm_le_zero_iff.1 (le_of_forall_pos_le_add fun ε hε => ?_)))
  refine (h1 (min c (ε / K)) (lt_min hc (div_pos hε hK)) (min_le_left _ _)).trans ?_
  rw [zero_add]
  exact (mul_le_mul_of_nonneg_left (min_le_right _ _) hK.le).trans (mul_div_cancel₀ ε hK.ne').le

omit [NeZero N] in
/-- **The quadruple at the background** (Core, `lem:component-weight`(iv), "At the background, with `A' = 0`, `K = 0`, `ψ = 0`, and `p = J(U_{n+1})`"). -/
theorem pairRemainder_background (S : SeqDom) (F₀ : Config N (SequenceAverages.N0 S)) (p : Form1 N (SequenceAverages.N0 S)) :
    (⟨AverageHolo.moveC F₀ (PairConcrete.aC S • (0 : Form1 N (SequenceAverages.N0 S))), 0, 0,
      pairRemainder S Set.univ F₀ (AverageHolo.moveC F₀ (PairConcrete.aC S • (0 : Form1 N (SequenceAverages.N0 S)))) 0 0 p⟩ : Quad S N) = ⟨F₀, 0, 0, p⟩ := by
  rw [smul_zero, AverageHolo.moveC_zero]
  refine congrArg (fun q : Form1 N (SequenceAverages.N0 S) => (⟨F₀, 0, 0, q⟩ : Quad S N)) (funext fun μ => funext fun x => ?_)
  have h : IsInteriorBond S Set.univ μ x := ⟨⟨mem_univ _, mem_univ _⟩, fun ν _ => ⟨⟨mem_univ _, mem_univ _, mem_univ _, mem_univ _⟩, mem_univ _, mem_univ _, mem_univ _, mem_univ _⟩⟩
  simp only [pairRemainder, ite_eq_left h, sub_self, add_zero]

/-- The points near the set of a walk lie in its support. -/
theorem DomainSeq.mem_walkSupport_of_dinf_le {S : Scales} {e : ℕ} {he : e ≤ S.mT} {R : ℕ} [NeZero R] (D : DomainSeq S e he R) {n : ℕ} (hg : e + n ≤ S.mT + S.k)
    (h2e : 2 ≤ e) {X₀ : Set (Site (SequenceAverages.N0 D.toSeqDom))} {x : Site S.size} (hx : x.cast D.size_eq_N0 ∈ X₀) {y : Site S.size}
    (hy : dinf x y ≤ 2 * S.L ^ (n + 1)) : y ∈ D.walkSupport hg X₀ := by
  by_contra h
  have hxY : x ∈ (S.grid (e + n) hg).unionSites (D.meetingCubes hg X₀) :=
    mem_unionSites.2 (by classical exact Finset.mem_filter.2 ⟨Finset.mem_univ _, x, hx, rfl⟩)
  have h6 := (S.grid (e + n) hg).distGE_unionSites (r := 1) (X := D.meetingCubes hg X₀) (Y := (Cubes.enlarge (D.meetingCubes hg X₀))ᶜ)
    (fun c hc c' hc' h7 => (Finset.mem_compl.1 hc') (Cubes.mem_enlarge.2 ⟨c, hc, h7⟩)) x hxY y
    (mem_unionSites.2 (Finset.mem_compl.2 fun h7 => h (mem_unionSites.2 h7)))
  rw [one_mul] at h6
  have h4 : S.L ^ (e + n) ≤ dinf x y := h6.trans (Nat.sub_le _ _)
  have h3L := S.three_le_L
  have h5 : 3 * S.L ^ (n + 1) ≤ S.L ^ (n + 2) := by rw [pow_succ S.L (n + 1), mul_comm]; exact Nat.mul_le_mul_left _ h3L
  have h6 : S.L ^ (n + 2) ≤ S.L ^ (e + n) := Nat.pow_le_pow_right S.L_pos (by omega)
  have h7 : 1 ≤ S.L ^ (n + 1) := pow_pos S.L_pos _
  omega

/-- The configurations `U_ι(F)` have their values in `G`. -/
theorem DomainSeq.walkField_mem {S : Scales} {e : ℕ} {he : e ≤ S.mT} {R : ℕ} [NeZero R] (D : DomainSeq S e he R) (P : BoundaryNumbers G S e R) {n : ℕ}
    (hn : n + 1 ≤ S.k) (hg : e + n ≤ S.mT + S.k) (F : GField G S.size) (X : Set (Site (SequenceAverages.N0 D.toSeqDom))) (μ : Fin 4)
    (x : Site (SequenceAverages.N0 D.toSeqDom)) : D.walkField P hn hg F X μ x ∈ G.carrier := by
  have h : ∀ {a b : ℕ} (e : a = b) (V : GField G a) (μ : Fin 4) (x : Site b), V.toConfig.cast e μ x ∈ G.carrier := by
    rintro a _ rfl V μ x
    exact SetLike.coe_mem _
  exact h _ _ μ x

/-- The quadruple `(U, 0, 0, J(U))` of a gauge field is real. -/
theorem conj_quad_of_gauge {T : SeqDom} (hG : G.LieInput) {U : Config N (SequenceAverages.N0 T)} (hU : ∀ μ x, U μ x ∈ G.carrier) :
    (⟨U, 0, 0, current (PairConcrete.aC T) hG U⟩ : Quad T N).conj = ⟨U, 0, 0, current (PairConcrete.aC T) hG U⟩ := by
  have h1 : (fun μ x => (current (PairConcrete.aC T) hG U μ x)ᴴ) = current (PairConcrete.aC T) hG U :=
    funext fun μ => funext fun x => (G.mem_lie_iff.1 (current_mem_lie hG _ hU μ x)).2
  unfold Quad.conj
  rw [conjCfg_of_gauge hU]
  simp only [Pi.zero_apply, Matrix.conjTranspose_zero]
  exact congrArg (fun p => (⟨U, 0, 0, p⟩ : Quad T N)) h1

/-- **The potentials of the uncut walks at `A' = 0`** (Core, `lem:component-weight`(v), "At a pair `(U, J(U))` whose gauge field is in the axial gauge"): the
configurations are `U_ι(F)`, and the matrices are `1`. -/
theorem exists_uncutPot_background (hG : G.LieInput) (hcx : G.carrier ≤ G.complexified) (hr : G.IsLogRadius r) (L : ℕ) :
    ∃ c : ℝ, 0 < c ∧ ∀ {S : Scales}, S.L = L → 2 ≤ S.mT → ∀ {e : ℕ} {he : e ≤ S.mT} {R : ℕ} [NeZero R] (D : DomainSeq S e he R) (P : BoundaryNumbers G S e R),
      P.r = r → P.𝔱 = TransportRule.mean S P.hr P.hG → 2 ≤ e → ∀ {n : ℕ} (hn : n + 1 ≤ D.toSeqDom.k)
      {rM : ℝ} {f : ActNums} {mw : ℕ} {hmw : mw ≤ (oldSeq D.toSeqDom n).mM} {hC : RetainedBaseCells (oldSeq D.toSeqDom n) mw} {γ CD : ℝ}
      {ΩD : Set (Tor (ellT D.toSeqDom.L D.toSeqDom.mT))} [Fact (D.toSeqDom.IsWide ΩD)] (A : ActStep hG rM f hn hmw hC ΩD γ CD) (hg : e + n ≤ S.mT + S.k) {F : GField G S.size} {α : ℝ}, 0 ≤ α → α ≤ c → 0 ≤ f.γr →
    ∀ {Sb : Set (Bd D.toSeqDom n)}, Sb ⊆ bStarO D.toSeqDom n →
    ∀ {κc : Type*} {comp : SequenceIndex.LBond (walkSeq D.toSeqDom n mw hmw hC) → κc} {Yc : κc → Set (Site (SequenceAverages.N0 D.toSeqDom))}
      {Y : Finset A.cubes.Idx},
      (∀ ι X, (A.outerω Sb ι).X ⊆ Yc X → let W := D.walkSupport hg (A.outerω Sb ι).X
        W ⊆ D.Ω n ∧ SupportField.restrict W F ∈ regularFields D W P.hG α ∧ ∀ x ∈ W, ∀ l < D.toDomSeq.sc x, P.𝔱.chainStep P.hr F l x = 1) →
    ∀ {𝒜 : A.outerI Sb → (Fin 4 → Site (nn S.blockRadius S.mT S.k 0) → Mat) → Form1 N (SequenceAverages.N0 D.toSeqDom)}
      {w : A.outerI Sb → (Fin 4 → Site (nn S.blockRadius S.mT S.k 0) → Mat) → Site (SequenceAverages.N0 D.toSeqDom) → GLN} {c₁ C₂ : ℝ},
      (∀ ι X, (A.outerω Sb ι).X ⊆ Yc X → IsMovedMinimiser D P (D.walkSupport hg (A.outerω Sb ι).X) n hn F c₁ C₂ (𝒜 ι) (w ι)) →
    ∀ {Φ : Quad (walkSeq D.toSeqDom n mw hmw hC) N}, A.AdmOn Y Φ →
    let Z : A.outerI Sb → Fin 4 → Site (nn S.blockRadius S.mT S.k 0) → Mat := fun ι =>
      cutAd (D.walkSupport hg (A.outerω Sb ι).X) (1 : Site S.size → G.carrier) (D.pairForm 0)
    let U : A.outerI Sb → Config N (SequenceAverages.N0 D.toSeqDom) := fun ι =>
      AverageHolo.moveC (D.walkField P hn hg F (A.outerω Sb ι).X) (PairConcrete.aC D.toSeqDom • 𝒜 ι (Z ι))
    let Ψ₀ : A.outerI Sb → Quad (walkSeq D.toSeqDom n mw hmw hC) N := fun ι =>
      ⟨D.walkField P hn hg F (A.outerω Sb ι).X, 0, 0, current (PairConcrete.aC D.toSeqDom) hG (D.walkField P hn hg F (A.outerω Sb ι).X)⟩
    (∀ ι X, (A.outerω Sb ι).X ⊆ Yc X →
        WalkFamilies.Admissible A.hD f.RW (f.dom G γ (T := walkSeq D.toSeqDom n mw hmw hC) n (hM := A.hM) (hR := A.hR)) (A.outerω Sb ι).X (Ψ₀ ι)) →
    (∀ φ, A.uncutPot Sb comp Yc Y Φ (fun ι => ⟨U ι, 0, 0, current (PairConcrete.aC D.toSeqDom) hG (U ι)⟩)
      (fun ι x => (D.cStepTransport n hn (AverageHolo.moveC (F.cast S.size_eq_nn).toConfig (Z ι)) (x.cast D.size_eq_N0.symm))⁻¹ * w ι (Z ι) x) φ =
        A.uncutPot Sb comp Yc Y Φ Ψ₀ (fun _ _ => 1) φ) ∧
    ∀ φ δ, A.changePot Sb comp Yc Y (fun ι => ⟨U ι, 0, 0, current (PairConcrete.aC D.toSeqDom) hG (U ι)⟩)
      (fun ι x => (D.cStepTransport n hn (AverageHolo.moveC (F.cast S.size_eq_nn).toConfig (Z ι)) (x.cast D.size_eq_N0.symm))⁻¹ * w ι (Z ι) x) φ δ =
        A.changePot Sb comp Yc Y Ψ₀ (fun _ _ => 1) φ δ := by
  obtain ⟨c, hc, H⟩ := DomainSeq.exists_cStepTransport_eq_one (N := N) hG hcx hr L
  refine ⟨c, hc, ?_⟩
  intro S hSL hmT e he R _ D P hPr hPt h2e n hn rM f mw hmw hC γ CD ΩD _ A hg F α hα hαc hγr Sb hSb κc comp Yc Y hY 𝒜 w c₁ C₂ hAw Φ hΦ Z U Ψ₀ hadm
  have hnk : n ≤ S.k := Nat.le_of_succ_le hn
  have hZ : ∀ ι, Z ι = 0 := fun ι => funext fun μ => funext fun x => by
    show (if _ then Ad _ (PairConcrete.aC D.toSeqDom • (0 : Mat)) else 0) = 0
    rw [smul_zero, Ad, mul_zero, zero_mul, ite_self]
  have hU : ∀ ι X, (A.outerω Sb ι).X ⊆ Yc X → U ι = D.walkField P hn hg F (A.outerω Sb ι).X := fun ι X hX => by
    show AverageHolo.moveC _ (PairConcrete.aC D.toSeqDom • 𝒜 ι (Z ι)) = _
    rw [hZ ι, (hAw ι X hX).form_zero, smul_zero, AverageHolo.moveC_zero]
  have hΨ : ∀ ι X, (A.outerω Sb ι).X ⊆ Yc X →
      (⟨U ι, 0, 0, current (PairConcrete.aC D.toSeqDom) hG (U ι)⟩ : Quad (walkSeq D.toSeqDom n mw hmw hC) N) = Ψ₀ ι := fun ι X hX => by rw [hU ι X hX]
  obtain ⟨b, hb⟩ := A.outer_family hγr hSb
  have hone : ∀ ι X, (A.outerω Sb ι).X ⊆ Yc X → ∀ x' ∈ (A.outerω Sb ι).X,
      (D.cStepTransport n hn (AverageHolo.moveC (F.cast S.size_eq_nn).toConfig (Z ι)) (x'.cast D.size_eq_N0.symm))⁻¹ * w ι (Z ι) x' = 1 := fun ι X hX x' hx' => by
    obtain ⟨x, rfl⟩ := Site.cast_surjective D.size_eq_N0 x'
    obtain ⟨h1, h2, h3⟩ := hY ι X hX
    have hW : ∀ y, dinf x y ≤ 2 * S.L ^ (n + 1) → y ∈ D.walkSupport hg (A.outerω Sb ι).X := fun y hy => D.mem_walkSupport_of_dinf_le hg h2e hx' hy
    have hP : ∀ y ν σ, plaqCorners y ν σ ⊆ D.walkSupport hg (A.outerω Sb ι).X → (plaqDev F (y, ν, σ) : ℝ) ≤ α * (S.spacing 0 / S.spacing n) ^ 2 := fun y ν σ h => by
      have h4 := plaqDev_extend_le_of_mem_regularFields D P.hG hα h2 F hnk (Finset.subset_inter h (h.trans h1))
      rwa [SupportField.extend_restrict] at h4
    have h4 := H hSL hmT D P hPr hPt hn hα hαc hP x hW
      (fun hxΩ => h3 x (hW x (by rw [dinf_self]; exact Nat.zero_le _)) n ((D.toDomSeq.mem_iff x (n + 1)).1 hxΩ))
    show (D.cStepTransport n hn (AverageHolo.moveC _ (Z ι)) ((x.cast D.size_eq_N0).cast D.size_eq_N0.symm))⁻¹ * w ι (Z ι) (x.cast D.size_eq_N0) = 1
    rw [Site.cast_symm_cast, hZ ι, AverageHolo.moveC_zero, h4, (hAw ι X hX).gauge_zero, inv_one, one_mul]
  have hadm' := fun ι X (_ : (A.outerω Sb ι).dom A.cubes (D.toSeqDom.L ^ n) = Y) (hX : (A.outerω Sb ι).X ⊆ Yc X) => (hΨ ι X hX).symm ▸ hadm ι X hX
  have hΨ' : ∀ ι X, (A.outerω Sb ι).dom A.cubes (D.toSeqDom.L ^ n) = Y → (A.outerω Sb ι).X ⊆ Yc X →
      (⟨U ι, 0, 0, current (PairConcrete.aC D.toSeqDom) hG (U ι)⟩ : Quad (walkSeq D.toSeqDom n mw hmw hC) N).EqOn (Ψ₀ ι) (A.outerω Sb ι).X :=
    fun ι X _ hX => by rw [hΨ ι X hX]; exact Quad.EqOn.refl _ _
  exact ⟨fun φ => A.uncutPot_congr hb (hΦ.mono A.uncutSet_subset) hadm' (Quad.EqOn.refl Φ _) hΨ' (fun ι X _ hX => hone ι X hX) fun _ _ => rfl,
    fun φ δ => A.changePot_congr hb hΦ hadm' hΨ' (fun ι X _ hX => hone ι X hX) φ δ⟩

/-- **`ℜ(A) = Σ_X ℜ(X)`** (Core, `lem:component-weight`(iv)), at a gauge field `F` in the axial gauge, for the potentials of `exists_uncutPotentials` at `A' = 0`,
`K = 0`, `ψ = 0`, `p = J(F)`, collected into the domains of the grid `H` of the next scale; the walks which stay are admissible for their quadruples. -/
theorem MinimiserConstants.exists_sum_remainderTerm [ConnectedSpace G.carrier] (hr : G.IsLogRadius r) (hG : G.LieInput) (L : ℕ) (hL28 : 28 ≤ L) (hLo : Odd L) :
    ∃ (c5' B2' : ℝ) (m₁ : ℕ), 0 < c5' ∧ 0 ≤ B2' ∧ ∀ K : MinimiserConstants G r L, K.IsMinimalOrbit hr hG →
    ∃ eMc₀ : ℕ, ∀ eMc : ℕ, eMc₀ ≤ eMc → ∃ c₀ C₀ : ℝ, 0 < c₀ ∧ 0 < C₀ ∧
    ∀ {S : Scales}, S.L = L → 2 ≤ S.mT → ∀ {e : ℕ} {he : e ≤ S.mT} {R : ℕ} [NeZero R] (D : DomainSeq S e he R) (P : BoundaryNumbers G S e R),
      P.r = r → P.eMc = eMc → P.𝔱 = TransportRule.mean S P.hr P.hG → P.M₁ = K.M₁ → P.a₀v = K.a₀v → P.a₁v = K.a₁v →
    ∀ (_ : K.eM₁ ≤ S.mT + S.k) {n : ℕ} (hn : n + 1 ≤ D.toSeqDom.k), D.Ω (n + 2) = ∅ → eMc + 5 ≤ e →
      10 * D.toSeqDom.L ^ D.toSeqDom.mM < D.toSeqDom.L ^ D.toSeqDom.mT →
    ∀ {rM : ℝ} {f : ActNums} {mw : ℕ} {hmw : mw ≤ (oldSeq D.toSeqDom n).mM} {hC : RetainedBaseCells (oldSeq D.toSeqDom n) mw} {γ CD : ℝ}
      {ΩD : Set (Tor (ellT D.toSeqDom.L D.toSeqDom.mT))} [Fact (D.toSeqDom.IsWide ΩD)] (A : ActStep hG rM f hn hmw hC ΩD γ CD), 6 * S.L * (21 * S.L) * S.L ^ m₁ ≤ S.L ^ mw →
      0 < f.cGam' → f.cGam' ≤ f.cGam → f.cGam ≤ f.cE → f.cE ≤ f.ccube → f.ccube ≤ 1 / 48 → 0 < γ → 0 < f.β → f.β < 1 →
    ∀ (hg : e + n ≤ S.mT + S.k) {F : GField G S.size} {α : ℝ}, 0 < α → α ≤ c₀ →
      ((2 * f.RW + 20) * S.L * (S.L : ℝ) ^ mw + 2 * (S.L : ℝ) ^ m₁) * ((S.L : ℝ) ^ 3 * α) ≤ c5' →
      2 * (S.L : ℝ) ^ 2 * B2' * ((2 * f.RW + 20) * S.L * (S.L : ℝ) ^ mw + 2 * (S.L : ℝ) ^ m₁) * ((S.L : ℝ) ^ 3 * α) ≤ f.cGam' / 2 →
      64 * (S.L : ℝ) ^ 6 * α ≤ γ → α ≤ 1 / (48 * Real.sqrt N) →
    C₀ * α < min (1 / (48 * Real.sqrt N)) (min (f.cGam' / (8 * (S.L : ℝ) ^ 4)) (γ / (64 * (S.L : ℝ) ^ 6 * (1 + 2560 * N)))) → 0 ≤ f.γr →
    ∀ {Sb : Set (Bd D.toSeqDom n)}, Sb ⊆ bStarO D.toSeqDom n →
    ∀ {κc : Type*} {comp : SequenceIndex.LBond (walkSeq D.toSeqDom n mw hmw hC) → κc} {Yc : κc → Set (Site (SequenceAverages.N0 D.toSeqDom))},
      (∀ ι X, (A.outerω Sb ι).X ⊆ Yc X → let W := D.walkSupport hg (A.outerω Sb ι).X
        W ⊆ D.Ω n ∧ SupportField.restrict W F ∈ regularFields D W P.hG α ∧ ∀ x ∈ W, ∀ l < D.toDomSeq.sc x, P.𝔱.chainStep P.hr F l x = 1) →
    ∀ {𝒜 : A.outerI Sb → (Fin 4 → Site (nn S.blockRadius S.mT S.k 0) → Mat) → Form1 N (SequenceAverages.N0 D.toSeqDom)}
      {w : A.outerI Sb → (Fin 4 → Site (nn S.blockRadius S.mT S.k 0) → Mat) → Site (SequenceAverages.N0 D.toSeqDom) → GLN} {c₁ C₂ : ℝ},
      (∀ ι X, (A.outerω Sb ι).X ⊆ Yc X → IsMovedMinimiser D P (D.walkSupport hg (A.outerω Sb ι).X) n hn F c₁ C₂ (𝒜 ι) (w ι)) →
    ∀ (H : CubeGrid (SequenceAverages.N0 D.toSeqDom)), A.cubes.side ∣ H.side →
    let F₀ : Config N (SequenceAverages.N0 D.toSeqDom) := F.toConfig.cast D.size_eq_N0
    let Φ : Quad (walkSeq D.toSeqDom n mw hmw hC) N := ⟨F₀, 0, 0, current (PairConcrete.aC D.toSeqDom) hG F₀⟩
    let Z : A.outerI Sb → Fin 4 → Site (nn S.blockRadius S.mT S.k 0) → Mat := fun ι =>
      cutAd (D.walkSupport hg (A.outerω Sb ι).X) (1 : Site S.size → G.carrier) (D.pairForm 0)
    let U : A.outerI Sb → Config N (SequenceAverages.N0 D.toSeqDom) := fun ι =>
      AverageHolo.moveC (D.walkField P hn hg F (A.outerω Sb ι).X) (PairConcrete.aC D.toSeqDom • 𝒜 ι (Z ι))
    let Ψ₀ : A.outerI Sb → Quad (walkSeq D.toSeqDom n mw hmw hC) N := fun ι =>
      ⟨D.walkField P hn hg F (A.outerω Sb ι).X, 0, 0, current (PairConcrete.aC D.toSeqDom) hG (D.walkField P hn hg F (A.outerω Sb ι).X)⟩
    (∀ ι X, (A.outerω Sb ι).X ⊆ Yc X →
      WalkFamilies.Admissible A.hD f.RW (f.dom G γ (T := walkSeq D.toSeqDom n mw hmw hC) n (hM := A.hM) (hR := A.hR)) (A.outerω Sb ι).X (Ψ₀ ι)) ∧
    (∀ {σ : CoordSetting G (r0 (hS D.toSeqDom) rM) (hS D.toSeqDom) D.toSeqDom.mT D.toSeqDom.k n}, A.Bg Sb Φ σ → A.Bg (bStarO D.toSeqDom n) Φ σ →
    ∀ {φ a : SequenceIndex.LBond (walkSeq D.toSeqDom n mw hmw hC) → Mat}, (∀ c, φ c ∈ G.lieC) → restrBonds (A.outerSet Sb) φ = φ → ActStep.IsInnerMean (ΩD := ΩD) hG Sb Φ σ φ a →
    ∑ X ∈ Cubes.domains H.num, A.remainderTerm H (fun Y => A.cutPot Sb comp Yc Y Φ φ +
        A.uncutPot Sb comp Yc Y Φ (fun ι => ⟨U ι, 0, 0, current (PairConcrete.aC D.toSeqDom) hG (U ι)⟩)
          (fun ι x => (D.cStepTransport n hn (AverageHolo.moveC (F.cast S.size_eq_nn).toConfig (Z ι)) (x.cast D.size_eq_N0.symm))⁻¹ * w ι (Z ι) x) φ) X =
      1 / 2 * A.weightForm Sb comp Yc Ψ₀ φ -
        1 / 2 * ∑ c, ntr (φ c * (GB hG ΩD Φ σ (bStarO D.toSeqDom n) φ - GB hG ΩD Φ σ (bStarO D.toSeqDom n) a) c)) ∧
    (∀ {σ : CoordSetting G (r0 (hS D.toSeqDom) rM) (hS D.toSeqDom) D.toSeqDom.mT D.toSeqDom.k n}, A.Bg Sb Φ σ →
    ∀ φ δ : SequenceIndex.LBond (walkSeq D.toSeqDom n mw hmw hC) → Mat,
    ∑ X ∈ Cubes.domains H.num, A.remainderTerm H (fun Y => A.changePot Sb comp Yc Y (fun ι => ⟨U ι, 0, 0, current (PairConcrete.aC D.toSeqDom) hG (U ι)⟩)
          (fun ι x => (D.cStepTransport n hn (AverageHolo.moveC (F.cast S.size_eq_nn).toConfig (Z ι)) (x.cast D.size_eq_N0.symm))⁻¹ * w ι (Z ι) x) φ δ) X =
      1 / 2 * (A.weightForm Sb comp Yc Ψ₀ φ - A.weightForm Sb comp Yc Ψ₀ (φ + δ))) ∧
    -- the reality of the terms
    (∀ {σ : CoordSetting G (r0 (hS D.toSeqDom) rM) (hS D.toSeqDom) D.toSeqDom.mT D.toSeqDom.k n}, A.Bg Sb Φ σ →
    ∀ {φ δ : SequenceIndex.LBond (walkSeq D.toSeqDom n mw hmw hC) → Mat}, (∀ c, (φ c)ᴴ = φ c) → (∀ c, (δ c)ᴴ = δ c) → ∀ X : Finset H.Idx,
      starRingEnd ℂ (A.remainderTerm H (fun Y => A.cutPot Sb comp Yc Y Φ φ + A.uncutPot Sb comp Yc Y Φ (fun ι => ⟨U ι, 0, 0, current (PairConcrete.aC D.toSeqDom) hG (U ι)⟩)
          (fun ι x => (D.cStepTransport n hn (AverageHolo.moveC (F.cast S.size_eq_nn).toConfig (Z ι)) (x.cast D.size_eq_N0.symm))⁻¹ * w ι (Z ι) x) φ) X) =
          A.remainderTerm H (fun Y => A.cutPot Sb comp Yc Y Φ φ + A.uncutPot Sb comp Yc Y Φ (fun ι => ⟨U ι, 0, 0, current (PairConcrete.aC D.toSeqDom) hG (U ι)⟩)
          (fun ι x => (D.cStepTransport n hn (AverageHolo.moveC (F.cast S.size_eq_nn).toConfig (Z ι)) (x.cast D.size_eq_N0.symm))⁻¹ * w ι (Z ι) x) φ) X ∧
      starRingEnd ℂ (A.remainderTerm H (fun Y => A.changePot Sb comp Yc Y (fun ι => ⟨U ι, 0, 0, current (PairConcrete.aC D.toSeqDom) hG (U ι)⟩)
          (fun ι x => (D.cStepTransport n hn (AverageHolo.moveC (F.cast S.size_eq_nn).toConfig (Z ι)) (x.cast D.size_eq_N0.symm))⁻¹ * w ι (Z ι) x) φ δ) X) =
          A.remainderTerm H (fun Y => A.changePot Sb comp Yc Y (fun ι => ⟨U ι, 0, 0, current (PairConcrete.aC D.toSeqDom) hG (U ι)⟩)
          (fun ι x => (D.cStepTransport n hn (AverageHolo.moveC (F.cast S.size_eq_nn).toConfig (Z ι)) (x.cast D.size_eq_N0.symm))⁻¹ * w ι (Z ι) x) φ δ) X) ∧
    -- the potentials vanish at the sets at whose bonds the outer field vanishes
    ∀ {σ : CoordSetting G (r0 (hS D.toSeqDom) rM) (hS D.toSeqDom) D.toSeqDom.mT D.toSeqDom.k n}, A.Bg Sb Φ σ →
    ∀ (Y : Finset A.cubes.Idx) (φ δ : SequenceIndex.LBond (walkSeq D.toSeqDom n mw hmw hC) → Mat),
      ((∀ c, WalkFamilies.cm c ∈ cubeSet A.cubes Y → φ c = 0) → A.cutPot Sb comp Yc Y Φ φ + A.uncutPot Sb comp Yc Y Φ (fun ι => ⟨U ι, 0, 0, current (PairConcrete.aC D.toSeqDom) hG (U ι)⟩)
          (fun ι x => (D.cStepTransport n hn (AverageHolo.moveC (F.cast S.size_eq_nn).toConfig (Z ι)) (x.cast D.size_eq_N0.symm))⁻¹ * w ι (Z ι) x) φ = 0) ∧
      ((∀ c, WalkFamilies.cm c ∈ cubeSet A.cubes Y → δ c = 0) → A.changePot Sb comp Yc Y (fun ι => ⟨U ι, 0, 0, current (PairConcrete.aC D.toSeqDom) hG (U ι)⟩)
          (fun ι x => (D.cStepTransport n hn (AverageHolo.moveC (F.cast S.size_eq_nn).toConfig (Z ι)) (x.cast D.size_eq_N0.symm))⁻¹ * w ι (Z ι) x) φ δ = 0) := by
  have hcx : G.carrier ≤ G.complexified := AverageHolo.carrier_le_complexified G G.isClosed_mats G.isConnected_carrier
  obtain ⟨c5', B2', m₁, hc5, hB2, H₁⟩ := MinimiserConstants.exists_isStayMove_isUncut (N := N) hr hG L hL28 hLo
  obtain ⟨ct, hct, H₂⟩ := exists_uncutPot_background (N := N) hG hcx hr L
  refine ⟨c5', B2', m₁, hc5, hB2, fun K hK => ?_⟩
  obtain ⟨eMc₀, HK⟩ := H₁ K hK
  refine ⟨eMc₀, fun eMc heMc => ?_⟩
  obtain ⟨c₀, C₀, hc₀, hC₀, HL⟩ := HK eMc heMc
  refine ⟨min c₀ ct, C₀, lt_min hc₀ hct, hC₀, ?_⟩
  intro S hSL hmT2 e he R _ D P hPr hPe hPt hPM hPa₀ hPa₁ heM₁ n hn hΩ heMe hmT rM f mw hmw hC γ CD ΩD _ A h126 hc0 hc1 hc2 hc3 hc48 hγ hβ hβ1 hg F α hα hαc
    n1 n2 n3 n4 hCc hγr Sb hSb κc comp Yc hY 𝒜 w c₁ C₂ hAw H hH F₀ Φ Z U Ψ₀
  obtain ⟨h1, h2⟩ := HL hSL D P hPr hPe hPt hPM hPa₀ hPa₁ heM₁ hn hΩ heMe hmT A h126 hc0 hc1 hc2 hc3 hc48 hγ hβ hβ1 hg hα (hαc.trans (min_le_left _ _))
    n1 n2 n3 n4 _ rfl hCc Sb Yc hY
  have hε : 0 ≤ 2 / (min (1 / (48 * Real.sqrt N)) (min (f.cGam' / (8 * (S.L : ℝ) ^ 4)) (γ / (64 * (S.L : ℝ) ^ 6 * (1 + 2560 * N)))) / (C₀ * α)) + 4 * (C₀ * α) := by
    have h3 : 0 < C₀ * α := mul_pos hC₀ hα
    exact add_nonneg (div_nonneg zero_le_two (div_nonneg (h3.trans hCc).le h3.le)) (by positivity)
  have h3 := fun {σ : CoordSetting G (r0 (hS D.toSeqDom) rM) (hS D.toSeqDom) D.toSeqDom.mT D.toSeqDom.k n} (h : A.Bg Sb Φ σ) (Y : Finset A.cubes.Idx) =>
    H₂ hSL hmT2 D P hPr hPt (by omega) hn A hg hα.le (hαc.trans (min_le_right _ _)) hγr hSb (comp := comp) (Y := Y) hY hAw (h.good.1.mono (Set.subset_univ _))
      (fun ι X hX => (h2 _ ι X rfl hX).1)
  refine ⟨fun ι X hX => (h2 _ ι X rfl hX).1, fun {σ} h h' {φ a} hf hfo ha => ?_, fun {σ} h φ δ => ?_, fun {σ} h {φ δ} hφ hδ X => ?_, fun {σ} h Y φ δ => ⟨fun hφ => ?_, fun hδ => ?_⟩⟩
  rotate_left
  · refine Eq.trans ?_ (A.sum_changePot (comp := comp) h hγr hSb hcx hε h1 φ δ)
    unfold ActStep.remainderTerm
    rw [sum_collectedPotential hH fun Y hY => Cubes.mem_domains.1 hY]
    refine (Finset.sum_congr rfl fun Y _ => (h3 h Y).2 φ δ).trans (Finset.sum_subset (Finset.subset_univ _) fun Y _ hY => ?_)
    rw [Cubes.mem_domains] at hY
    exact A.changePot_of_not_isConn hY φ δ
  · have hUG : ∀ ι μ x, D.walkField P hn hg F (A.outerω Sb ι).X μ x ∈ G.carrier := fun ι => D.walkField_mem P hn hg F _
    have hr : ∀ ι, (Ψ₀ ι).conj = Ψ₀ ι := fun ι => conj_quad_of_gauge hG (hUG ι)
    have h1' : ∀ _ : A.outerI Sb, ∀ _ : Site (SequenceAverages.N0 (walkSeq D.toSeqDom n mw hmw hC)), (1 : GLN) ∈ G.carrier := fun _ _ => G.carrier.one_mem
    refine ⟨A.remainderTerm_real (fun Y => ?_) X, A.remainderTerm_real (fun Y => ?_) X⟩
    · rw [(h3 h Y).1 φ]
      exact (map_add _ _ _).trans (congrArg₂ (· + ·) (A.cutPot_real hγr hSb (h.good.1.mono (Set.subset_univ _)) h.conj hφ)
        (A.uncutPot_real h.conj (fun ι _ _ => hr ι) (fun ι _ _ => h1' ι) hφ))
    · rw [(h3 h Y).2 φ δ]
      exact A.changePot_real (fun ι _ _ => hr ι) (fun ι _ _ => h1' ι) hφ hδ
  · have hΦ : A.AdmOn Y Φ := h.good.1.mono (Set.subset_univ _)
    exact (congrArg₂ (· + ·) (A.cutPot_eq_zero hγr hSb hΦ hφ) (((h3 h Y).1 φ).trans (A.uncutPot_eq_zero hγr hSb hΦ (fun ι X hι hX => (h2 Y ι X hι hX).1) hφ))).trans (add_zero 0)
  · rw [(h3 h Y).2 φ δ]
    exact A.changePot_eq_zero hγr hSb hcx hε le_rfl zero_le_one (h.good.1.mono (Set.subset_univ _)) (fun Y' _ => h2 Y') φ hδ
  refine Eq.trans ?_ (A.sum_remainderTerm H hH h h' hγr hSb hcx hε h1 hf hfo ha)
  refine Finset.sum_congr rfl fun X _ => A.remainderTerm_congr H fun Y _ _ => congrArg (A.cutPot Sb comp Yc Y Φ φ + ·) ((h3 h Y).1 φ)

end WilsonLoop

end CoreLean

end
