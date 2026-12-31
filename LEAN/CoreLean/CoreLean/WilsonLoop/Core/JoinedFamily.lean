module

public import CoreLean.StepSymMap
public import CoreLean.WilsonLoop.Core.CreatedDomain
public import CoreLean.WilsonLoop.Core.CreatedTermsCorr
public import CoreLean.WilsonLoop.Core.JoinedMoves

@[expose] public section

/-!
# Families of pairs with their transports in the domains of the old terms

Core (`BALABAN_CORE.tex`), `prop:chain-membership`(ii), with the continuation along a formation in `def:other-terms`(i). A pair of the step with the forms of its
second entry is joined to real pairs by a holomorphic family of such pairs with the same gauge field. The moved pairs over the members of the family lie in the
domains of the old terms, together with their transports along the isometries of the grids. This property is carried along the isometries of the grid of the new
terms, and it implies the condition `MovesOver` for the domain of the new term.

* `RTermFamily.OrbitMem`: the transports of a pair lie in the domains of a family; `OrbitMem.transport`: the property for a transport of the pair.
* `FluctStep.PairFam`, `PairFam.IsFormed`: the families.
* `PairFam.IsFormed.movesOver`: the condition for the new term.
* `PairFam.IsFormed.push`: the transport of a family along a map of the step given by a symmetry.
-/

open Set Filter
open scoped Classical Matrix Matrix.Norms.L2Operator Topology

noncomputable section

namespace CoreLean
namespace WilsonLoop

open Lattices SeqDom SequenceAverages SequenceOperators RetainedGauge RetainedVariational PairConcrete LatticePaths
  SpaceStability MovedPlaquette RetainedSmallField WalkFamilies

variable {N : ℕ} [NeZero N] {G : GaugeGroup N}

section Orbit

variable {S : SeqDom} {π r : CubeGrid (SequenceAverages.N0 S)} {R : RTermFamily N π}

/-- **The transports of a pair lie in the domains of the family**: those along the symmetries of the grid without shift, and along all of them if the set of the
term fits in half the torus. -/
def RTermFamily.OrbitMem (R : RTermFamily N π) (r : CubeGrid (SequenceAverages.N0 S)) (X : Finset π.Idx)
    (q : Config N (SequenceAverages.N0 S) × Form1 N (SequenceAverages.N0 S)) : Prop :=
  ∀ h ∈ π.gridSymms r, h.shift = 0 ∨ FitsHalfTorus (R.sites X) → ∀ (Y : Finset π.Idx) (_ : Y = X.image h.site)
    (e : R.sites Y = (R.sites X).image (π.liftSymm h).site), (pairRestrict (R.sites X) q).transport (π.liftSymm h) e ∈ R.domain Y

/-- The pair itself lies in the domain. -/
theorem RTermFamily.OrbitMem.mem {X : Finset π.Idx} {q : Config N (SequenceAverages.N0 S) × Form1 N (SequenceAverages.N0 S)} (h : R.OrbitMem r X q) :
    q ∈ R.pairSet X := by
  have h1 : X = X.image (1 : LatticeSymm π.num).site := by
    rw [show (1 : LatticeSymm π.num).site = id from funext LatticeSymm.one_site, Finset.image_id]
  have e : R.sites X = (R.sites X).image (π.liftSymm 1).site := (congrArg R.sites h1).trans (R.sites_image 1 X)
  have h2 := h 1 (one_mem _) (.inl rfl) X h1 e
  rwa [PairOn.transport_eq_self π.liftSymm_one e] at h2

/-- **The transports of a transport.** -/
theorem RTermFamily.OrbitMem.transport {𝔘 : (X : Finset π.Idx) → Set (PairOn N (R.sites X))} {ρ' : CubeGrid (SequenceAverages.N0 S)} {ϱ κ : ℝ}
    (hR : R.IsBounded G 𝔘 ρ' ϱ κ) {X : Finset π.Idx} (hX : X ∈ Cubes.domains π.num) {q q' : Config N (SequenceAverages.N0 S) × Form1 N (SequenceAverages.N0 S)}
    (h0 : R.OrbitMem r X q) {k : LatticeSymm π.num} (hk : k ∈ π.gridSymms r) (hc : k.shift = 0 ∨ FitsHalfTorus (R.sites X)) {Y : Finset π.Idx}
    (hY : Y = X.image k.site) {W : Set (Site (SequenceAverages.N0 S))} (hW : (R.sites X : Set (Site (SequenceAverages.N0 S))) ⊆ W)
    {σ : Equiv.Perm (Fin 4)} (hσ : σ = k.perm) {f : Site (SequenceAverages.N0 S) → Site (SequenceAverages.N0 S)} (hf : ∀ x, f x = (π.liftSymm k).site x)
    (h1 : ∀ μ, ∀ x ∈ bondsOf W μ, q'.1 (σ μ) (f x) = q.1 μ x) (h2 : ∀ μ x, IsInteriorBond S W μ x → q'.2 (σ μ) (f x) = q.2 μ x) : R.OrbitMem r Y q' := by
  intro h hh hc' Z hZ e'
  have e : R.sites Y = (R.sites X).image (π.liftSymm k).site := hY ▸ R.sites_image k X
  have hks : ∀ μ, (π.liftSymm k).sign μ = true := (CubeGrid.mem_gridSymms.1 hk).1
  have hhs : ∀ μ, (π.liftSymm h).sign μ = true := (CubeGrid.mem_gridSymms.1 hh).1
  have hZ' : Z = X.image (h * k).site := by
    rw [hZ, hY, Finset.image_image]
    exact Finset.image_congr fun x _ => (h.mul_site k x).symm
  have e₂ : R.sites Z = (R.sites X).image (π.liftSymm (h * k)).site := by rw [hZ']; exact R.sites_image _ X
  have hZd : Z ∈ Cubes.domains π.num :=
    Cubes.mem_domains.2 (hZ' ▸ ((h * k).cubeMap.isConn_image (Finset.subset_univ X)).2 (Cubes.mem_domains.1 hX))
  have hE := (pairRestrict_transport hks e hW hσ hf h1 h2).transport (hY := e') hhs
  refine (hR.interior_local Z hZd _ _ hE).1.2 ?_
  rw [PairOn.transport_transport (π.liftSymm_mul h k) hhs hks e e' e₂]
  refine h0 (h * k) (mul_mem hh hk) ?_ Z hZ' e₂
  rcases hc with hk0 | hf
  · rcases hc' with hh0 | hf
    · exact .inl (by rw [LatticeSymm.shift_mul, hk0, LatticeSymm.site_zero, hh0])
    · refine .inr ?_
      have h3 : R.sites X = (R.sites Y).image (π.liftSymm k⁻¹).site := by
        rw [← R.sites_image, hY, Finset.image_image]
        have h4 : (k⁻¹).site ∘ k.site = id := by
          funext x
          rw [LatticeSymm.site_inv]
          exact k.invSite_site x
        rw [h4, Finset.image_id]
      rw [h3]
      exact hf.image_site (CubeGrid.mem_gridSymms.1 (inv_mem hk)).1
  · exact .inr hf

end Orbit

section Symm

variable {S : SeqDom} {hG : G.LieInput}

section Sets

variable (g : LatSym S) {A B : Set (Site (SequenceAverages.N0 S))} (h : ∀ x, g.e x ∈ B ↔ x ∈ A)
include h

theorem symm_bond {μ : Fin 4} {x : Site (SequenceAverages.N0 S)} : g.e x ∈ bondsOf B (g.σ μ) ↔ x ∈ bondsOf A μ := by
  show g.e x ∈ B ∧ g.e x + unit _ (g.σ μ) ∈ B ↔ x ∈ A ∧ x + unit _ μ ∈ A
  rw [← g.e_unit, h, h]

theorem symm_plaq {μ ν : Fin 4} {x : Site (SequenceAverages.N0 S)} : PlaqIn B (g.σ μ) (g.σ ν) (g.e x) ↔ PlaqIn A μ ν x := by
  unfold PlaqIn
  rw [← g.e_unit, ← g.e_unit, ← g.e_unit, h, h, h, h]

theorem symm_interior {μ : Fin 4} {x : Site (SequenceAverages.N0 S)} : IsInteriorBond S B (g.σ μ) (g.e x) ↔ IsInteriorBond S A μ x := by
  constructor
  · refine fun hx => ⟨(symm_bond g h).1 hx.1, fun ν hν => ?_⟩
    have h2 := hx.2 (g.σ ν) fun e => hν (g.σ.injective e)
    rw [← g.e_sub_unit, symm_plaq g h, symm_plaq g h] at h2
    exact h2
  · refine fun hx => ⟨(symm_bond g h).2 hx.1, fun ν hν => ?_⟩
    obtain ⟨ν, rfl⟩ := g.σ.surjective ν
    rw [← g.e_sub_unit, symm_plaq g h, symm_plaq g h]
    exact hx.2 ν fun e => hν (by rw [e])

end Sets

/-- **The moved pairs over two pairs which correspond under a symmetry of the lattice** correspond, for the transported field. -/
theorem pairMove_symm (g : LatSym S) {q q' : Config N (SequenceAverages.N0 S) × Form1 N (SequenceAverages.N0 S)}
    (h1 : ∀ μ x, q'.1 (g.σ μ) (g.e x) = q.1 μ x) (h2 : ∀ μ x, q'.2 (g.σ μ) (g.e x) = q.2 μ x) (H : Form1 N (SequenceAverages.N0 S)) :
    (∀ μ x, (pairMove hG q' (g.cfg H)).1 (g.σ μ) (g.e x) = (pairMove hG q H).1 μ x) ∧
      ∀ μ x, (pairMove hG q' (g.cfg H)).2 (g.σ μ) (g.e x) = (pairMove hG q H).2 μ x := by
  have hE : ∀ μ x, expMul (aC S) (g.cfg H) q'.1 (g.σ μ) (g.e x) = expMul (aC S) H q.1 μ x := fun μ x => by
    show expU ((Complex.I * aC S) • g.cfg H (g.σ μ) (g.e x)) * q'.1 (g.σ μ) (g.e x) = expU ((Complex.I * aC S) • H μ x) * q.1 μ x
    rw [g.cfg_apply, h1]
  exact ⟨hE, fun μ x => GridMaps.movedSecond_agree hG rfl (g.agree h1 x 4) (g.fagree H x 4) (g.agree hE x 4) μ (h2 μ x)⟩

/-- **The trimmed forms agree with the forms** where the conditions on the set read them, for skew forms with values in `𝔤^c`. -/
theorem BaseForms.trim_spec {X : Set (Tor (ellT S.L S.mT))} {F : BaseForms N S} (hl : F.IsLieC G) (hsk : ∀ μ ν x, F.K ν μ x = -F.K μ ν x) :
    (∀ μ, ∀ x ∈ bondsOf (RetainedSmallField.fineSet S X) μ, (F.trim hG X).A μ x = F.A μ x) ∧
      (∀ μ ν x, μ ≠ ν → PlaqIn (RetainedSmallField.fineSet S X) μ ν x → (F.trim hG X).K μ ν x = F.K μ ν x) ∧
      (∀ x ∈ RetainedSmallField.fineSet S X, (F.trim hG X).ψ x = F.ψ x) ∧
      ∀ μ x, IsInteriorBond S (RetainedSmallField.fineSet S X) μ x → (F.trim hG X).p μ x = F.p μ x := by
  refine ⟨fun μ x hx => ?_, fun μ ν x hne hx => ?_, fun x hx => ?_, fun μ x hx => ?_⟩
  · exact (ite_eq_left hx).trans (toLieC_of_mem (hl.A μ x))
  · refine (ite_eq_left (⟨hne, hx⟩ : μ ≠ ν ∧ PlaqIn (RetainedSmallField.fineSet S X) μ ν x)).trans ?_
    have e : (1 / 2 : ℂ) • (F.K μ ν x - F.K ν μ x) = F.K μ ν x := by
      rw [hsk μ ν x, sub_neg_eq_add, ← two_smul ℂ, smul_smul]
      norm_num
    rw [e]
    exact toLieC_of_mem (hl.K μ ν x)
  · exact (ite_eq_left hx).trans (toLieC_of_mem (hl.ψ x))
  · exact (ite_eq_left hx).trans (toLieC_of_mem (hl.p μ x))

/-- The second entry formed with the trimmed forms, at the interior bonds of the set. -/
theorem BaseForms.trim_second {X : Set (Tor (ellT S.L S.mT))} {F : BaseForms N S} (hl : F.IsLieC G) (hsk : ∀ μ ν x, F.K ν μ x = -F.K μ ν x)
    (V : Config N (SequenceAverages.N0 S)) {μ : Fin 4} {x : Site (SequenceAverages.N0 S)} (hx : IsInteriorBond S (RetainedSmallField.fineSet S X) μ x) :
    (F.trim hG X).second V μ x = F.second V μ x := by
  obtain ⟨-, h2, h3, h4⟩ := BaseForms.trim_spec (hG := hG) (X := X) hl hsk
  show Ds2 (aC S) V (F.trim hG X).K μ x + D0 (aC S) V (F.trim hG X).ψ μ x + (F.trim hG X).p μ x = Ds2 (aC S) V F.K μ x + D0 (aC S) V F.ψ μ x + F.p μ x
  have e1 : Ds2 (aC S) V (F.trim hG X).K μ x = Ds2 (aC S) V F.K μ x := Ds2_congr_stencil (fun _ _ => rfl) fun ν hν =>
    ⟨h2 ν μ x hν (RetainedSmallField.plaqIn_swap (hx.2 ν hν).1), h2 ν μ _ hν (RetainedSmallField.plaqIn_swap (hx.2 ν hν).2)⟩
  have e2 : D0 (aC S) V (F.trim hG X).ψ μ x = D0 (aC S) V F.ψ μ x := by
    unfold D0 Dfw
    rw [h3 _ hx.1.1, h3 _ hx.1.2]
  rw [e1, e2, h4 μ x hx]

/-- **The numbers of the trimmed forms.** -/
theorem BaseNums.trim {X : Set (Tor (ellT S.L S.mT))} {n : ℕ} {β t : ℝ} {V : Config N (SequenceAverages.N0 S)} {F : BaseForms N S}
    (h : BaseNums G S X n β t V F) (hN : 2 * (S.L ^ n + 2) < SequenceAverages.N0 S) : BaseNums G S X n β t V (F.trim hG X) := by
  have hl := BaseForms.trim_isLieC (hG := hG) (X := X) F
  obtain ⟨h1, h2, h3, h4⟩ := BaseForms.trim_spec (hG := hG) (X := X) h.isLieC h.skew
  refine ⟨hl.A, hl.K, hl.ψ, hl.p, BaseForms.trim_skew F, h.nonneg, fun μ x hx => ?_, fun μ ν x hx => ?_, fun μ ν x hne hx => ?_,
    fun μ ν x x' Γ hne hb hxx hd hs => ?_, fun x hx => ?_, fun x x' Γ hb hxx hd hs => ?_, fun μ x hx => ?_⟩
  · rw [h1 μ x hx]; exact h.A_sup μ x hx
  · have e : Transports.gradU (aC S) V (F.trim hG X).A (μ, ν) x = Transports.gradU (aC S) V F.A (μ, ν) x := by
      show Dfw (aC S) V μ ((F.trim hG X).A ν) x = Dfw (aC S) V μ (F.A ν) x
      unfold Dfw
      rw [h1 ν x ⟨hx.1, hx.2.2.1⟩, h1 ν _ ⟨hx.2.1, hx.2.2.2⟩]
    rw [e]; exact h.A_grad μ ν x hx
  · rw [h2 μ ν x hne hx]; exact h.K_sup μ ν x hne hx
  · obtain ⟨p1, p2⟩ := RetainedSmallField.plaqIn_of_box hb (by omega)
    rw [h2 μ ν x hne p1, h2 μ ν x' hne p2]; exact h.K_holder μ ν x x' Γ hne hb hxx hd hs
  · rw [h3 x hx]; exact h.ψ_sup x hx
  · obtain ⟨p1, p2⟩ := sites_of_box hb (by omega)
    rw [h3 x p1, h3 x' p2]; exact h.ψ_holder x x' Γ hb hxx hd hs
  · rw [h4 μ x hx]; exact h.p_sup μ x hx

end Symm

end WilsonLoop

namespace WalkFamilies

open Lattices SeqDom SequenceAverages SequenceIndex WalkBridge WalkLocal PartitionUnity MultiscaleAverages
  RetainedGauge RetainedUnit SequenceOperators CompressedInverse ConcretePairing RetainedSmallField LatticePaths
  ActStep Contracted Contracted.Grid RetainedVariational GridMaps BlockFormDirichlet.LayerBump
open CoreLean.WilsonLoop (FinerIdx BaseForms pairForms FormsAnalyticAt FormsReal MovesInto pairMove CubeGrid LatticeSymm FitsHalfTorus stepGrid MoveNums
  ef_mem_gset_iff gset_enlarge_subset exists_map_eq_of_mem_gset symm_bond symm_plaq symm_interior)

variable {N : ℕ} [NeZero N] {G : GaugeGroup N} {hG : G.LieInput} {R₀ : SeqDom} {P₀ : DerivedConstants hG R₀.L} {ν : SettingNumbers}
  {κ mm aV0 aV1 B₃ εBF cloc : ℝ} {k n mM : ℕ} {ρ : RefNumbers} {α₀ α₁ E₀ : ℝ} {𝔫 : FluctNums}
  {𝒢 : StepGeometry hG R₀ P₀ ν κ mm aV0 aV1 B₃ εBF cloc k n mM} {𝒞 : StepCouplings ρ 𝒢 α₀ α₁ E₀} {X : FluctStep 𝔫 𝒢 𝒞}

namespace FluctStep

/-- **A family of pairs on the union of the cubes of `Z` with one gauge field**, and the forms of their entries. -/
structure PairFam (X : FluctStep 𝔫 𝒢 𝒞) (Z : Finset (scaleGrid 𝒢.S (n + 1)).Idx) where
  U : SupportedConfig 𝒢.S (RetainedSmallField.fineSet 𝒢.S (X.gs Z)) N
  q : ℂ → PairOn (N := N) 𝒢.S (X.gs Z)
  A : ℂ → XBonds 𝒢.S (X.gs Z) → Matrix (Fin N) (Fin N) ℂ
  K : ℂ → Form2 N (SequenceAverages.N0 𝒢.S)
  ψ : ℂ → Form0 N (SequenceAverages.N0 𝒢.S)
  p : ℂ → Form1 N (SequenceAverages.N0 𝒢.S)

variable {Z : Finset (scaleGrid 𝒢.S (n + 1)).Idx}

/-- The forms of a member of the family. -/
def PairFam.forms (f : X.PairFam Z) (z : ℂ) : BaseForms N 𝒢.S := pairForms 𝒢.S (X.gs Z) (f.A z) (f.K z) (f.ψ z) (f.p z)

variable {β Λ ts : ℝ} {ϱ : Fin (n + 1) → ℝ}

/-- **The pairs of the family for the parameters on the segment from `−i` to `i`** have representatives with the radii `a₀`, `a₁`, the forms are holomorphic
there and real for the real parameters near `0`, and the pairs moved by the fields with the numbers `t_*` lie in the domains of the old terms, together with their
transports. -/
structure PairFam.IsFormed (f : X.PairFam Z) (P : OldRTerms hG 𝒢.S 𝒢.step.lt_k.le β κ Λ ϱ) (rg : Fin (n + 1) → CubeGrid (SequenceAverages.N0 𝒢.S)) (ts : ℝ)
    {Br : ℝ} (hBr : 1 ≤ Br) (a₀ a₁ : ℝ) : Prop where
  /-- the restrictions of the pair `z = i` are arguments of the classes of the old regular terms -/
  args : PairArgs 𝒢.OD 𝒞.T (X.gs Z) (f.q Complex.I) f.U
  rep : ∀ y ∈ Icc (-1 : ℝ) 1, 𝒢.StepRep Br hBr (X.gs Z) a₀ a₁ (f.q (y * Complex.I)) f.U (f.A (y * Complex.I)) (f.K (y * Complex.I)) (f.ψ (y * Complex.I))
    (f.p (y * Complex.I))
  holo : ∀ y ∈ Icc (-1 : ℝ) 1, FormsAnalyticAt (X.gs Z) f.forms (y * Complex.I)
  real : ∀ᶠ r : ℝ in 𝓝 0, FormsReal G (X.gs Z) (f.forms r)
  mem : ∀ y ∈ Icc (-1 : ℝ) 1, ∀ i ∈ P.T, coarseSet 𝒢.S 𝒢.step.lt_k i.hat ⊆ Z → ∀ H : Form1 N (SequenceAverages.N0 𝒢.S), (∀ ν x, H ν x ∈ G.lieC) →
    FieldBounds 𝒢.S i.dom n (X.Ur f.U) β ts H →
      (P.R i.1).OrbitMem (rg i.1) i.2 (pairMove hG (pairConfig 𝒢.S (f.q (y * Complex.I)), formValue 𝒢.S (X.gs Z) (f.q (y * Complex.I)).2) H)

variable {F : WalkNums} {γ B κp c₁₂ C₁₉ a₃ a₅ αb C₁₇ : ℝ}
  {O : StepObjs hG 𝔫.rM F 𝒢.step.lt_k X.hmw X.hC 𝒢.ΩD 𝒢.Q 𝒢.D.U γ B κp c₁₂ C₁₉ a₃ a₅ αb C₁₇} {mv : MoveNums} {Bb cΓ t : ℝ}

/-- **The condition on the moved pairs over a pair which is joined to real pairs** (`prop:chain-membership`(ii)): the pair `z = i` of such a family. -/
theorem PairFam.IsFormed.movesOver {f : X.PairFam Z} {P : OldRTerms hG 𝒢.S 𝒢.step.lt_k.le F.β κ mv.Λ ϱ} {rg : Fin (n + 1) → CubeGrid (SequenceAverages.N0 𝒢.S)}
    {Br : ℝ} {hBr : 1 ≤ Br} {a₀ a₁ : ℝ} (h : f.IsFormed P rg mv.ts hBr a₀ a₁) (h₀ : 0 ≤ a₀) (hs : X.StepSource O t Bb cΓ) (ν' : X.CreatedNums F κp c₁₂ C₁₉ P.T mv Bb t ϱ)
    (hJ : 4 * max a₁ a₀ < 𝒢.S.L * mv.tJ) : (createdInput P hs ν').MovesOver Z (f.q Complex.I) f.U (f.A Complex.I) := by
  intro i hi
  obtain ⟨hiT, hiZ⟩ := CreatedInput.mem_on.1 hi
  have hdom : i.dom ⊆ X.gs Z := CreatedInput.dom_subset hiZ
  have hs' : RetainedSmallField.fineSet 𝒢.S i.dom ⊆ RetainedSmallField.fineSet 𝒢.S (X.gs Z) := preimage_mono hdom
  have hN1 := X.two_lt
  have hN : 2 * (𝒢.S.L ^ n + 2) < SequenceAverages.N0 𝒢.S := by
    have h3 : 𝒢.S.L ^ n ≤ 𝒢.S.L ^ (n + 1) := Nat.pow_le_pow_right 𝒢.S.Lpos (Nat.le_succ n)
    omega
  have hβ : 𝒢.Q.βd = F.β := ν'.βd_eq
  have hU : ∀ μ x, X.Ur f.U μ x ∈ G.carrier := fun μ x => by
    show supportedConfigValue 𝒢.S _ f.U μ x ∈ _
    unfold supportedConfigValue
    split_ifs with hb
    · exact (h.rep 1 ⟨by norm_num, le_rfl⟩).rep.real_mem _
    · exact G.carrier.one_mem
  have hsp := fun y (hy : y ∈ Icc (-1 : ℝ) 1) => WilsonLoop.PairConditions.pairForms_spec (h.rep y hy).rep.conditions h₀ (h.rep y hy).div hN1
  have hnum : ∀ y ∈ Icc (-1 : ℝ) 1, WilsonLoop.BaseNums G 𝒢.S i.dom n F.β (max a₁ a₀ / 𝒢.S.L) (X.Ur f.U) (f.forms (y * Complex.I)) := fun y hy =>
    hβ ▸ ((hsp y hy).2.2 i.dom hdom).finer 𝒢.Q.βd_pos.le
  have ho := P.isOldTerm hiT
  have hone : (((1 : ℝ) : ℂ)) * Complex.I = Complex.I := by rw [Complex.ofReal_one, one_mul]
  have h1 : (1 : ℝ) ∈ Icc (-1 : ℝ) 1 := ⟨by norm_num, le_rfl⟩
  have hn1 := hnum 1 h1
  have hsp1 := (hsp 1 h1).2.1
  rw [hone] at hn1 hsp1
  refine ⟨(f.forms Complex.I).trim hG i.dom, fun μ x hx => (BaseForms.trim_spec hn1.isLieC hn1.skew).1 μ x hx, fun μ x hx => ?_, ?_⟩
  · exact (BaseForms.trim_second hn1.isLieC hn1.skew _ hx).trans (hsp1 μ x (isInteriorBond_mono hs' hx)).symm
  refine WilsonLoop.MovesInto.of_family (t₀ := max a₁ a₀ / 𝒢.S.L) ho X.lieC hU hN (fun y hy => ?_) (h.real.mono fun r hr => ?_) (fun _ => ?_)
    (fun y hy => (hnum y hy).trim hN) fun y hy H hH hb => ?_
  · have ha := h.holo y hy
    exact ⟨fun μ x hx => ha.A μ x ⟨hs' hx.1, hs' hx.2⟩, fun μ ν x hne hx => ha.K μ ν x hne (RetainedSmallField.plaqIn_mono 𝒢.S hs' hx),
      fun x hx => ha.ψ x (hs' hx), fun μ x hx => ha.p μ x (isInteriorBond_mono hs' hx), fun μ x hx => ha.base μ x ⟨hs' hx.1, hs' hx.2⟩⟩
  · exact ⟨fun μ x hx => hr.A μ x ⟨hs' hx.1, hs' hx.2⟩, fun μ ν x hne hx => hr.K μ ν x hne (RetainedSmallField.plaqIn_mono 𝒢.S hs' hx),
      fun x hx => hr.ψ x (hs' hx), fun μ x hx => hr.p μ x (isInteriorBond_mono hs' hx), fun μ x hx => hr.base μ x ⟨hs' hx.1, hs' hx.2⟩⟩
  · show max a₁ a₀ / 𝒢.S.L < mv.tJ / 4
    have hL : (0 : ℝ) < 𝒢.S.L := by exact_mod_cast 𝒢.S.Lpos
    rw [div_lt_iff₀ hL]
    linarith only [hJ]
  · have hny := hnum y hy
    have hsy := hsp y hy
    obtain ⟨k1, k2⟩ := WilsonLoop.pairMove_agree (hG := hG) (S := 𝒢.S) (X := i.dom)
      (q := (((f.forms (y * Complex.I)).trim hG i.dom).cfg (X.Ur f.U), ((f.forms (y * Complex.I)).trim hG i.dom).second (X.Ur f.U)))
      (q' := (pairConfig 𝒢.S (f.q (y * Complex.I)), formValue 𝒢.S (X.gs Z) (f.q (y * Complex.I)).2))
      (fun μ x hx => by
        refine Eq.trans ?_ (hsy.1 μ x ⟨hs' hx.1, hs' hx.2⟩).symm
        exact congrArg (fun M => expU ((Complex.I * PairConcrete.aC 𝒢.S) • M) * X.Ur f.U μ x) ((BaseForms.trim_spec hny.isLieC hny.skew).1 μ x hx))
      (fun μ x hx => (BaseForms.trim_second hny.isLieC hny.skew _ hx).trans (hsy.2.1 μ x (isInteriorBond_mono hs' hx)).symm) H
    exact (ho.congr _ _ k1 k2).2 (h.mem y hy i hiT hiZ H hH hb).mem

section Push

variable {𝒱 : LAPots 𝔫 hG R₀ P₀ ν κ mm aV0 aV1 B₃ εBF cloc k n mM ρ α₀ α₁ E₀} {W : Finset (scaleGrid 𝒢.S (n + 1)).Idx}

/-- **The transport of a family of pairs along a map of the step.** -/
def PairFam.push (f : X.PairFam Z) (m : StepMap X X 𝒱 W) (hZ : Z ⊆ W) : X.PairFam (m.im Z) where
  U := (m.push hZ (f.U, f.A 0)).1
  q z := m.push hZ (f.q z)
  A z := (m.push hZ (f.U, f.A z)).2
  K z := fun μ ν => (m.D.restr hZ).W.τ.transport (gfine 𝒢.S (n + 1) Z) 0 (f.K z ((m.D.restr hZ).W.τ.σ.symm μ) ((m.D.restr hZ).W.τ.σ.symm ν))
  ψ z := (m.D.restr hZ).W.τ.transport (gfine 𝒢.S (n + 1) Z) 0 (f.ψ z)
  p z := fun μ => (m.D.restr hZ).W.τ.transport (gfine 𝒢.S (n + 1) Z) 0 (f.p z ((m.D.restr hZ).W.τ.σ.symm μ))

variable (m : StepMap X X 𝒱 W) (hZ : Z ⊆ W) (g : LatSym 𝒢.S) (hσ : m.τ.σ = g.σ) (hτ : ∀ x, m.τ.map x = g.e x)
include hτ

include hZ in
theorem push_fine (x : Site (SequenceAverages.N0 𝒢.S)) :
    g.e x ∈ RetainedSmallField.fineSet 𝒢.S (X.gs (m.im Z)) ↔ x ∈ RetainedSmallField.fineSet 𝒢.S (X.gs Z) := by
  have him : m.τ.map '' gfine 𝒢.S (n + 1) Z = gfine 𝒢.S (n + 1) (m.im Z) := (m.D.restr hZ).image_gfine
  refine (Set.ext_iff.1 him.symm (g.e x)).trans ⟨?_, fun hx => ⟨x, hx, hτ x⟩⟩
  rintro ⟨x', hx', e⟩
  exact g.e.injective ((hτ x').symm.trans e) ▸ hx'

include hσ

/-- **The values of the transported pair** at the image of every bond. -/
theorem push_value (q : PairOn (N := N) 𝒢.S (X.gs Z)) (μ : Fin 4) (x : Site (SequenceAverages.N0 𝒢.S)) :
    pairConfig 𝒢.S (m.push hZ q) (g.σ μ) (g.e x) = pairConfig 𝒢.S q μ x ∧
      formValue 𝒢.S (X.gs (m.im Z)) (m.push hZ q).2 (g.σ μ) (g.e x) = formValue 𝒢.S (X.gs Z) q.2 μ x := by
  have hb : (g.σ μ, g.e x) ∈ supportBondSet 𝒢.S (RetainedSmallField.fineSet 𝒢.S (X.gs (m.im Z))) ↔
      (μ, x) ∈ supportBondSet 𝒢.S (RetainedSmallField.fineSet 𝒢.S (X.gs Z)) := symm_bond g (push_fine m hZ g hτ)
  by_cases hx : (μ, x) ∈ supportBondSet 𝒢.S (RetainedSmallField.fineSet 𝒢.S (X.gs Z))
  · have hx' := hb.2 hx
    have e : (m.τ.σ μ, m.τ.map x) = (g.σ μ, g.e x) := Prod.ext (by rw [hσ]) (hτ x)
    have h1 := m.push_corr hZ q μ x hx (e ▸ hx')
    have key : ∀ (b : Fin 4 × Site (SequenceAverages.N0 𝒢.S)) (_ : b = (g.σ μ, g.e x)) (hb hb'),
        (m.push hZ q).1 ⟨b, hb⟩ = (m.push hZ q).1 ⟨(g.σ μ, g.e x), hb'⟩ ∧ (m.push hZ q).2 ⟨b, hb⟩ = (m.push hZ q).2 ⟨(g.σ μ, g.e x), hb'⟩ := by
      rintro _ rfl hb hb'; exact ⟨rfl, rfl⟩
    obtain ⟨k1, k2⟩ := key _ e (e ▸ hx') hx'
    exact ⟨((configValue_on 𝒢.S _ hx').trans (k1.symm.trans h1.1)).trans (configValue_on 𝒢.S _ hx).symm,
      ((formValue_on 𝒢.S _ hx').trans (k2.symm.trans h1.2)).trans (formValue_on 𝒢.S _ hx).symm⟩
  · have hx' := mt hb.1 hx
    constructor
    · show supportedConfigValue 𝒢.S _ (m.push hZ q).1 (g.σ μ) (g.e x) = supportedConfigValue 𝒢.S _ q.1 μ x
      unfold supportedConfigValue
      rw [dite_eq_right hx, dite_eq_right hx']
    · unfold formValue
      rw [dite_eq_right hx, dite_eq_right hx']

/-- **The forms of the transported family** at the images. -/
theorem PairFam.push_forms (f : X.PairFam Z) (z : ℂ) :
    (∀ μ x, ((f.push m hZ).forms z).A (g.σ μ) (g.e x) = (f.forms z).A μ x) ∧
      (∀ μ ν x, ((f.push m hZ).forms z).K (g.σ μ) (g.σ ν) (g.e x) = (f.forms z).K μ ν x) ∧
      (∀ x, ((f.push m hZ).forms z).ψ (g.e x) = (f.forms z).ψ x) ∧ ∀ μ x, ((f.push m hZ).forms z).p (g.σ μ) (g.e x) = (f.forms z).p μ x := by
  have hf := push_fine m hZ g hτ
  have hsub : gfine 𝒢.S (n + 1) Z ⊆ (m.D.restr hZ).W.X := Set.Subset.rfl
  have hσ' : ∀ μ, (m.D.restr hZ).W.τ.σ.symm (g.σ μ) = μ := fun μ => by
    rw [← hσ]; exact Equiv.symm_apply_apply m.τ.σ μ
  have ht : ∀ (φ : Site (SequenceAverages.N0 𝒢.S) → Matrix (Fin N) (Fin N) ℂ) {x}, x ∈ gfine 𝒢.S (n + 1) Z →
      (m.D.restr hZ).W.τ.transport (gfine 𝒢.S (n + 1) Z) 0 φ (g.e x) = φ x := fun φ x hx => by
    rw [← hτ x]; exact (m.D.restr hZ).W.τ.transport_map 0 φ hx (hsub hx)
  refine ⟨fun μ x => (push_value m hZ g hσ hτ (f.U, f.A z) μ x).2, fun μ ν x => ?_, fun x => ?_, fun μ x => ?_⟩
  · have hp := symm_plaq g hf (μ := μ) (ν := ν) (x := x)
    by_cases h : μ ≠ ν ∧ PlaqIn (RetainedSmallField.fineSet 𝒢.S (X.gs Z)) μ ν x
    · refine (ite_eq_left ⟨g.σ.injective.ne h.1, hp.2 h.2⟩).trans (Eq.trans ?_ (ite_eq_left h).symm)
      show (m.D.restr hZ).W.τ.transport _ 0 (f.K z _ _) (g.e x) = _
      rw [ht _ h.2.1, hσ', hσ']
    · exact (ite_eq_right fun h' => h ⟨fun e => h'.1 (congrArg g.σ e), hp.1 h'.2⟩).trans (ite_eq_right h).symm
  · by_cases h : x ∈ RetainedSmallField.fineSet 𝒢.S (X.gs Z)
    · exact (ite_eq_left ((hf x).2 h)).trans ((ht _ h).trans (ite_eq_left h).symm)
    · exact (ite_eq_right (mt (hf x).1 h)).trans (ite_eq_right h).symm
  · have hp := symm_interior g hf (μ := μ) (x := x)
    by_cases h : IsInteriorBond 𝒢.S (RetainedSmallField.fineSet 𝒢.S (X.gs Z)) μ x
    · refine (ite_eq_left (hp.2 h)).trans (Eq.trans ?_ (ite_eq_left h).symm)
      show (m.D.restr hZ).W.τ.transport _ 0 (f.p z _) (g.e x) = _
      rw [ht _ h.1.1, hσ']
    · exact (ite_eq_right (mt hp.1 h)).trans (ite_eq_right h).symm

omit hσ in
/-- **The set of the image of a term** is the image of its set. -/
theorem dom_symm {i : FinerIdx 𝒢.step.lt_k.le} (hi : coarseSet 𝒢.S 𝒢.step.lt_k i.hat ⊆ W) (x : Site (SequenceAverages.N0 𝒢.S)) :
    g.e x ∈ RetainedSmallField.fineSet 𝒢.S (i.map m.τ : FinerIdx 𝒢.step.lt_k.le).dom ↔ x ∈ RetainedSmallField.fineSet 𝒢.S i.dom := by
  have hnear : ∀ x, 𝒢.S.ef x ∈ gset 𝒢.S n i.natural → x ∈ gfine 𝒢.S (n + 1) W := fun x hx =>
    gset_mono hi (gset_enlarge_subset 𝒢.step.lt_k _ (gset_mono (i.natural_subset_enlarge (Finset.Subset.refl _)) hx))
  have key := fun x (hx : x ∈ gfine 𝒢.S (n + 1) W) =>
    FinerIdx.mem_dom_map m.τ rfl rfl rfl 𝒢.step.lt_k 𝒢.wide 𝒢.wide (hnS := 𝒢.step.lt_k.le) (hnS' := 𝒢.step.lt_k.le) hnear hx
  constructor
  · intro h
    have h1 : 𝒢.S.ef (g.e x) ∈ gset 𝒢.S n (i.natural.image (cubeφ m.τ n)) := by
      rw [← FinerIdx.natural_map m.τ rfl rfl rfl 𝒢.step.lt_k 𝒢.wide 𝒢.wide (hnS' := 𝒢.step.lt_k.le) hnear]
      exact (i.map m.τ : FinerIdx 𝒢.step.lt_k.le).dom_subset h
    obtain ⟨y, hy, e⟩ := exists_map_eq_of_mem_gset m.τ rfl rfl rfl 𝒢.step.lt_k 𝒢.wide 𝒢.wide 𝒢.step.lt_k.le 𝒢.step.lt_k.le hnear h1
    obtain rfl : y = x := g.e.injective ((hτ y).symm.trans e)
    refine (key y (hnear y hy)).1 ?_
    rw [e]; exact h
  · intro h
    have h1 := (key x (hnear x (i.dom_subset h))).2 h
    rw [hτ] at h1
    exact h1

/-- **The transport of a family of pairs along a map of the step given by a symmetry** `h` of the grid of the cubes: without shift, or for a set `W` which fits
in half the torus. The old terms are given on the torus, and their grids `𝗋_j` are preserved. -/
theorem PairFam.IsFormed.push {f : X.PairFam Z} {P : OldRTerms hG 𝒢.S 𝒢.step.lt_k.le 𝒢.Q.βd κ Λ ϱ} {rg : Fin (n + 1) → CubeGrid (SequenceAverages.N0 𝒢.S)}
    {Br : ℝ} {hBr : 1 ≤ Br} {a₀ a₁ : ℝ} (hf : f.IsFormed P rg ts hBr a₀ a₁) (hR : X.Radii Br a₀ a₁)
    {hGc : IsClosed G.mats} {hP₀ : P₀.Good} (H : StepMap.GridNums X F γ C₁₉ hGc hP₀) (hconn : IsConnected (G.carrier : Set (Matrix (Fin N) (Fin N) ℂ)ˣ))
    (hh : 1 ≤ hS R₀) (hPG : GridGood G hG hGc hconn (hS R₀) hh P₀)
    (hT : ∀ i ∈ P.T, ∀ Y, WilsonLoop.Cubes.IsConn Y → (⟨i.1, Y⟩ : FinerIdx 𝒢.step.lt_k.le) ∈ P.T) {ρ' : CubeGrid (SequenceAverages.N0 𝒢.S)}
    (hside : ∀ j, (rg j).side ∣ ρ'.side) {h : LatticeSymm (stepGrid 𝒢.S 𝒢.step.lt_k).num} (hh' : h ∈ (stepGrid 𝒢.S 𝒢.step.lt_k).gridSymms ρ')
    (hsymm : X.ArgsSymmetric 𝒱 ρ')
    (hσ' : g.σ = h.perm) (hτ' : ∀ x, g.e x = ((stepGrid 𝒢.S 𝒢.step.lt_k).liftSymm h).site x)
    (hc : h.shift = 0 ∨ FitsHalfTorus ((stepGrid 𝒢.S 𝒢.step.lt_k).unionSites W)) : (f.push m hZ).IsFormed P rg ts hBr a₀ a₁ := by
  have hsurj : ∀ (μ' : Fin 4) (y : Site (SequenceAverages.N0 𝒢.S)), ∃ μ x, g.σ μ = μ' ∧ g.e x = y := fun μ' y =>
    ⟨g.σ.symm μ', g.e.symm y, g.σ.apply_symm_apply μ', g.e.apply_symm_apply y⟩
  have hfine := push_fine m hZ g hτ
  have hform := f.push_forms m hZ g hσ hτ
  have hU0 : ∀ A, (m.push hZ (f.U, A)).1 = (f.push m hZ).U := fun A => rfl
  obtain ⟨hc0, hc1⟩ := H.radii Br a₀ a₁ hBr hR
  refine ⟨hsymm m hh' (hσ.trans hσ') (fun x => (hτ x).trans (hτ' x)) hc hZ _ _ hf.args _ _ (m.push_corr hZ _) fun μ x h h' => (m.push_corr hZ (f.U, f.A 0) μ x h h').1,
    fun y hy => m.rep_map hGc hconn hP₀ hh hPG H.ϱ_le H.mc_le hZ hBr hR.pos₀ hR.pos₁ hc0 hc1 (hf.rep y hy), fun y hy => ?_, hf.real.mono fun r hr => ?_,
    fun y hy i' hi' hiZ' H' hH' hb' => ?_⟩
  · have ha := hf.holo y hy
    refine ⟨fun μ' y' hx => ?_, fun μ' ν' y' hne hx => ?_, fun y' hx => ?_, fun μ' y' hx => ?_, fun _ _ _ => analyticAt_const⟩
    · obtain ⟨μ, x, rfl, rfl⟩ := hsurj μ' y'
      rw [show (fun z => ((f.push m hZ).forms z).A (g.σ μ) (g.e x)) = fun z => (f.forms z).A μ x from funext fun z => (hform z).1 μ x]
      exact ha.A μ x ((symm_bond g hfine).1 hx)
    · obtain ⟨μ, x, rfl, rfl⟩ := hsurj μ' y'
      obtain ⟨ν, rfl⟩ := g.σ.surjective ν'
      rw [show (fun z => ((f.push m hZ).forms z).K (g.σ μ) (g.σ ν) (g.e x)) = fun z => (f.forms z).K μ ν x from funext fun z => (hform z).2.1 μ ν x]
      exact ha.K μ ν x (fun e => hne (congrArg g.σ e)) ((symm_plaq g hfine).1 hx)
    · obtain ⟨-, x, -, rfl⟩ := hsurj 0 y'
      rw [show (fun z => ((f.push m hZ).forms z).ψ (g.e x)) = fun z => (f.forms z).ψ x from funext fun z => (hform z).2.2.1 x]
      exact ha.ψ x ((hfine x).1 hx)
    · obtain ⟨μ, x, rfl, rfl⟩ := hsurj μ' y'
      rw [show (fun z => ((f.push m hZ).forms z).p (g.σ μ) (g.e x)) = fun z => (f.forms z).p μ x from funext fun z => (hform z).2.2.2 μ x]
      exact ha.p μ x ((symm_interior g hfine).1 hx)
  · refine ⟨fun μ' y' hx => ?_, fun μ' ν' y' hne hx => ?_, fun y' hx => ?_, fun μ' y' hx => ?_, fun _ _ _ => G.zero_mem_lie⟩
    · obtain ⟨μ, x, rfl, rfl⟩ := hsurj μ' y'
      rw [(hform r).1 μ x]
      exact hr.A μ x ((symm_bond g hfine).1 hx)
    · obtain ⟨μ, x, rfl, rfl⟩ := hsurj μ' y'
      obtain ⟨ν, rfl⟩ := g.σ.surjective ν'
      rw [(hform r).2.1 μ ν x]
      exact hr.K μ ν x (fun e => hne (congrArg g.σ e)) ((symm_plaq g hfine).1 hx)
    · obtain ⟨-, x, -, rfl⟩ := hsurj 0 y'
      rw [(hform r).2.2.1 x]
      exact hr.ψ x ((hfine x).1 hx)
    · obtain ⟨μ, x, rfl, rfl⟩ := hsurj μ' y'
      rw [(hform r).2.2.2 μ x]
      exact hr.p μ x ((symm_interior g hfine).1 hx)
  -- the term is the image of a term whose set lies in `Z`
  obtain ⟨i, hiW, rfl, hcon⟩ := m.exists_finerMap_eq i' (hiZ'.trans (Finset.image_subset_image hZ))
  have hiT : i ∈ P.T := hT _ hi' i.2 (hcon (WilsonLoop.Cubes.mem_domains.1 (P.mem _ hi').1))
  have hiZ : coarseSet 𝒢.S 𝒢.step.lt_k i.hat ⊆ Z := fun c hc' => by
    have h1 : (m.D.φ (n + 1)) c ∈ m.im Z := by
      refine hiZ' ?_
      rw [m.finerMap_hat hiW, m.im_coarse (Finset.Subset.refl W) hiW]
      exact Finset.mem_image_of_mem _ hc'
    exact (m.D.isoP.mem_image_iff hZ (hiW hc')).1 h1
  obtain ⟨𝔘, r, hB, -⟩ := P.bounded i hiT
  have hik : (i.1 : ℕ) ≤ 𝒢.S.k := (Nat.lt_succ_iff.1 i.1.2).trans 𝒢.step.lt_k.le
  have hd : (FinerIdx.grid 𝒢.step.lt_k.le i.1).side ∣ (stepGrid 𝒢.S 𝒢.step.lt_k).side := pow_dvd_pow _ (Nat.add_le_add_left i.1.2.le _)
  have hdom := dom_symm m g hτ hiW
  have hN4 := StepGrid.four_lt 𝒢 𝒢.step.lt_k
  have hLn : 𝒢.S.L ^ n ≤ 𝒢.S.L ^ (n + 1) := Nat.pow_le_pow_right 𝒢.S.Lpos (Nat.le_succ n)
  have hLp : 0 < 𝒢.S.L ^ (n + 1) := Nat.pow_pos 𝒢.S.Lpos
  have hdW : RetainedSmallField.fineSet 𝒢.S i.dom ⊆ gfine 𝒢.S (n + 1) W := fun x hx =>
    gset_mono hiW (gset_enlarge_subset 𝒢.step.lt_k _ (gset_mono (i.natural_subset_enlarge (Finset.Subset.refl _)) (i.dom_subset hx)))
  -- the field is the transport of a field
  obtain ⟨H₀, hH₀⟩ : ∃ H₀ : Form1 N (SequenceAverages.N0 𝒢.S), H₀ = fun ν x => H' (g.σ ν) (g.e x) := ⟨_, rfl⟩
  have eH : g.cfg H₀ = H' := funext fun ν => funext fun y => by
    rw [hH₀]
    show H' (g.σ (g.σ.symm ν)) (g.e (g.e.symm y)) = _
    rw [Equiv.apply_symm_apply, Equiv.apply_symm_apply]
  have hb : FieldBounds 𝒢.S i.dom n (X.Ur f.U) 𝒢.Q.βd ts H₀ := by
    refine (g.fieldBounds_iff m.τ hσ hτ hdW (isCubeUnion_gset hik _) (by omega) (by omega)
      (fun μ x => (push_value m hZ g hσ hτ (f.U, 0) μ x).1) (Y := (i.map m.τ : FinerIdx 𝒢.step.lt_k.le).dom) (isCubeUnion_gset hik _) ?_).1 (eH.symm ▸ hb')
    ext y'
    constructor
    · rintro ⟨x, hx, rfl⟩
      rw [hτ]; exact (hdom x).2 hx
    · intro hy'
      obtain ⟨-, x, -, rfl⟩ := hsurj 0 y'
      exact ⟨x, (hdom x).1 hy', hτ x⟩
  have h0 := hf.mem y hy i hiT hiZ H₀ (fun ν x => by rw [hH₀]; exact hH' _ _) hb
  have himg : (i.map m.τ : FinerIdx 𝒢.step.lt_k.le).2 = i.2.image (CubeGrid.refineSymm (FinerIdx.grid 𝒢.step.lt_k.le i.1) (stepGrid 𝒢.S 𝒢.step.lt_k) h).site :=
    Finset.image_congr fun c hc' => cubeφ_eq_site m.τ 𝒢.step.lt_k i.1.2.le _ (fun x => by rw [CubeGrid.liftSymm_refineSymm _ hd, hτ]; exact hτ' x)
      (FinerIdx.subset_cubeS (fun x hx => gset_mono hiW (gset_enlarge_subset 𝒢.step.lt_k _ (gset_mono (i.natural_subset_enlarge (Finset.Subset.refl _)) hx))) hc')
  obtain ⟨k1, k2⟩ := WilsonLoop.pairMove_symm (hG := hG) g (q := (pairConfig 𝒢.S (f.q (y * Complex.I)), formValue 𝒢.S (X.gs Z) (f.q (y * Complex.I)).2))
    (q' := (pairConfig 𝒢.S (m.push hZ (f.q (y * Complex.I))), formValue 𝒢.S (X.gs (m.im Z)) (m.push hZ (f.q (y * Complex.I))).2))
    (fun μ x => (push_value m hZ g hσ hτ _ μ x).1) (fun μ x => (push_value m hZ g hσ hτ _ μ x).2) H₀
  rw [eH] at k1 k2
  refine h0.transport hB (P.mem i hiT).1 (CubeGrid.refineSymm_mem hh' hd (hside i.1)) ?_ himg hB.sites_subset hσ'
    (fun x => by rw [CubeGrid.liftSymm_refineSymm _ hd]; exact hτ' x) (fun μ x _ => k1 μ x) fun μ x _ => k2 μ x
  rcases hc with h1 | h1
  · exact .inl (CubeGrid.refineSymm_shift_eq_zero h1)
  · exact .inr (h1.mono fun x hx => CubeGrid.mem_unionSites.2 ((ef_mem_gset_iff 𝒢.step.lt_k).1 (hdW (hB.sites_subset hx))))

end Push

end FluctStep

end WalkFamilies
end CoreLean

end
