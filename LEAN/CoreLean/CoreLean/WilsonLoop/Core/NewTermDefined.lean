module

public import CoreLean.WilsonLoop.Core.DensityDefinedStep
public import CoreLean.WilsonLoop.Core.StepArgDomain
public import CoreLean.WilsonLoop.Core.StepArgCast

@[expose] public section

/-!
# The new terms of a step are defined at the moved pairs

Core, `thm:step-density`(iii). The clause on the domains (`FamilyData.IsDefined`) for the new boundary terms: the domain of the new family contains the arguments whose transforms and their conjugates lie in
the sets of the parts (`BoundaryFamily.exists_ofHasPart`), and the joined pairs have this property (`mem_domain_of_joined`). The family is a family over the lattice of the density; the pairs are pairs over
the lattice of the step.

* `BoundaryFamily.ReadsOn.mem_castGrid_cut`: the domain of the term cut to the support of the label, on the lattice of the step.
* `criterion_cast`: the criterion for the domain, on the lattice of the step.
-/

open Set Filter
open scoped Classical Matrix Matrix.Norms.L2Operator Topology

noncomputable section

namespace CoreLean.WilsonLoop

open RetainedUnit Lattices SeqDom SequenceAverages SequenceIndex RetainedGauge RetainedVariational MultiscaleAverages
  LatticePaths RelativeAverage WalkLocal PairConcrete WalkFamilies WalkBridge RetainedSmallField SequenceOperators BlockFormDirichlet BlockFormDirichlet.LayerBump
open Cubes CubeGrid Blocks

variable {N : ℕ} [NeZero N] {G : GaugeGroup N}

local notation "GLN" => (Matrix (Fin N) (Fin N) ℂ)ˣ

section Transport

variable {n n' j : ℕ} [NeZero n] [NeZero n'] {P : Type*} {π : CubeGrid n} {B : BoundaryFamily N π j P} {𝒟 : Set (Finset π.Idx)} {W : Finset (Site n)} {X : Finset π.Idx}

/-- **The domain of the term cut to the support of the label**, on a lattice whose size is written differently, at the restrictions of a pair on the torus, read on the original lattice. -/
theorem BoundaryFamily.ReadsOn.mem_castGrid_cut (hR : B.ReadsOn 𝒟 W) (hX : X ∈ 𝒟) (e : n = n') (π' : CubeGrid n') (hs : π'.side = π.side) {X' : Finset π'.Idx} (hXX : SameCubes e π' X X')
    {W' : Finset (Site n')} (hW : ∀ x, x.cast e ∈ W' ↔ x ∈ W) {Y' : Finset (Site n')} (hY : Y' = (B.support X).image (Site.cast e)) (q : (Fin 4 → Site n' → GLN) × Form1 N n') (F : ScaleForms N n')
    (p : P) (r : Site n' → GLN) (h : Fin j → Form1 N n') :
    (pairRestrict (((B.cut W).castGrid e π' hs).support X') q, r, h) ∈ ((B.cut W).castGrid e π' hs).domain X' F p ↔
      pullArgs e (fun x hx => hY ▸ Finset.mem_image_of_mem _ hx) (pairRestrict Y' q, cutRot W' r, h) ∈ B.domain X (fun l => Form1.cast e.symm (F l)) p := by
  subst e
  obtain rfl := CubeGrid.eq_of_side hs
  obtain rfl := hXX.eq
  obtain rfl : W' = W := Finset.ext fun x => hW x
  obtain rfl : Y' = B.support X' := hY.trans Finset.image_id
  exact (hR.cut_iff hX (pairRestrict (B.support X') q) F p r h).1

variable {Y : Finset (Site n)} {Y' : Finset (Site n')}

/-- **The criterion for the domain** of a family formed from parts, on a lattice whose size is written differently; the parts are given there (`castArgs`). -/
theorem criterion_cast {geo : BoundaryGeometry π} {Sb : ℕ → Set (Fin 4 × Site n)} {w k : ℕ} {Ω : ℕ → Finset (Site n)} {rb : BoundaryRadii} {ad : Set (Site n → GLN)}
    (e : n = n') (hY : Y' = Y.image (Site.cast e)) {𝒬 : Set (PairOn N Y)} {𝒜 : ScaleForms N n' → P → Set (BdArgs N n' j Y')} {Dom : ScaleForms N n → P → Set (BdArgs N n j Y)}
    (hB : ∀ F p (t : BdArgs N n j Y), t.2.1 ∈ ad → IsRotation G Ω rb j Y t.2.1 → IsBoundaryField G rb j (geo.boundaryBondsIn Sb Y) t.2.2 →
      (∀ u : Site n → GLN, (∀ x, u x ∈ G.carrier) → u * t.2.1 ∈ ad → (t.gauge u).normal W (BoundaryFamily.readBonds geo Sb w k X) ∈ castArgs e hY 𝒬 𝒜 (cutForms j F) p) →
      (∀ u : Site n → GLN, (∀ x, u x ∈ G.carrier) → u * t.2.1 ∈ ad → (t.conj.gauge u).normal W (BoundaryFamily.readBonds geo Sb w k X) ∈ castArgs e hY 𝒬 𝒜 (cutForms j (conjForms F)) p) → t ∈ Dom F p)
    (π' : CubeGrid n') (hs : π'.side = π.side) {X' : Finset π'.Idx} (hXX : SameCubes e π' X X') {W' : Finset (Site n')} (hW : ∀ x, x.cast e ∈ W' ↔ x ∈ W)
    {Ω' : ℕ → Finset (Site n')} (hΩ : ∀ i x, x.cast e ∈ Ω' i ↔ x ∈ Ω i) {Sb' : ℕ → Set (Fin 4 × Site n')} (hSb : ∀ i μ x, (μ, x.cast e) ∈ Sb' i ↔ (μ, x) ∈ Sb i)
    {ad' : Set (Site n' → GLN)} (had : ∀ r, r ∈ ad' ↔ (fun x : Site n => r (x.cast e)) ∈ ad) (h' : ∀ x ∈ Y, x.cast e ∈ Y') (F : ScaleForms N n') (p : P) (t : BdArgs N n' j Y')
    (h1 : t.2.1 ∈ ad') (h2 : IsRotation G Ω' rb j Y' t.2.1) (h3 : IsBoundaryField G rb j ((geo.castGrid e π' hs).boundaryBondsIn Sb' Y') t.2.2)
    (h4 : ∀ u : Site n' → GLN, (∀ x, u x ∈ G.carrier) → u * t.2.1 ∈ ad' →
      (pullArgs e h' ((t.gauge u).normal W' (BoundaryFamily.readBonds (geo.castGrid e π' hs) Sb' w k X'))).1 ∈ 𝒬 ∧
        (t.gauge u).normal W' (BoundaryFamily.readBonds (geo.castGrid e π' hs) Sb' w k X') ∈ 𝒜 (cutForms j F) p)
    (h5 : ∀ u : Site n' → GLN, (∀ x, u x ∈ G.carrier) → u * t.2.1 ∈ ad' →
      (pullArgs e h' ((t.conj.gauge u).normal W' (BoundaryFamily.readBonds (geo.castGrid e π' hs) Sb' w k X'))).1 ∈ 𝒬 ∧
        (t.conj.gauge u).normal W' (BoundaryFamily.readBonds (geo.castGrid e π' hs) Sb' w k X') ∈ 𝒜 (cutForms j (conjForms F)) p) :
    pullArgs e h' t ∈ Dom (fun l => Form1.cast e.symm (F l)) p := by
  subst e
  obtain rfl := CubeGrid.eq_of_side hs
  obtain rfl := hXX.eq
  obtain rfl : Y' = Y := hY.trans Finset.image_id
  obtain rfl : W' = W := Finset.ext fun x => hW x
  obtain rfl : Ω' = Ω := funext fun i => Finset.ext fun x => hΩ i x
  obtain rfl : Sb' = Sb := funext fun i => Set.ext fun b => hSb i b.1 b.2
  obtain rfl : ad' = ad := Set.ext fun r => had r
  exact hB F p t h1 h2 h3 h4 h5

/-- **A set of pairs of the kind `TermPairSet`** on a lattice whose size is written differently. -/
theorem TermPairSet.cast {𝒬 : Set (PairOn N Y)} (h : TermPairSet G W 𝒬) (e : n = n') (hY : Y' = Y.image (Site.cast e)) {W' : Finset (Site n')} (hW : ∀ x, x.cast e ∈ W' ↔ x ∈ W)
    (h' : ∀ x ∈ Y, x.cast e ∈ Y') : TermPairSet G W' {q : PairOn N Y' | (pullArgs (j := 0) e h' (q, 1, 0)).1 ∈ 𝒬} := by
  subst e
  obtain rfl : Y' = Y := hY.trans Finset.image_id
  obtain rfl : W' = W := Finset.ext fun x => hW x
  exact h

/-- **The support and the pieces of the boundary fields** of the transported sets. -/
theorem castGrid_support_reach {geo : BoundaryGeometry π} {w k : ℕ} (e : n = n') (hY : Y' = Y.image (Site.cast e)) (hg : Y = geo.support w k X) (hr : ∀ A ∈ geo.fieldReach w k X, A ⊆ geo.support w k X)
    (π' : CubeGrid n') (hs : π'.side = π.side) {X' : Finset π'.Idx} (hXX : SameCubes e π' X X') :
    Y' = (geo.castGrid e π' hs).support w k X' ∧ ∀ A ∈ (geo.castGrid e π' hs).fieldReach w k X', A ⊆ (geo.castGrid e π' hs).support w k X' := by
  subst e
  obtain rfl := CubeGrid.eq_of_side hs
  obtain rfl := hXX.eq
  exact ⟨(hY.trans Finset.image_id).trans hg, hr⟩

/-- **The bonds of the boundary fields which a term reads**, for the transported sets. -/
theorem castGrid_readBonds {geo : BoundaryGeometry π} {w k : ℕ} {Sb : ℕ → Set (Fin 4 × Site n)} (e : n = n') (π' : CubeGrid n') (hs : π'.side = π.side) {X' : Finset π'.Idx} (hXX : SameCubes e π' X X')
    {Sb' : ℕ → Set (Fin 4 × Site n')} (hSb : ∀ i μ x, (μ, x.cast e) ∈ Sb' i ↔ (μ, x) ∈ Sb i) (l : Fin j) :
    BoundaryFamily.readBonds (geo.castGrid e π' hs) Sb' w k X' l = {b : Fin 4 × Site n' | (b.1, b.2.cast e.symm) ∈ geo.reachBondsIn Sb w k X (l + 1)} := by
  subst e
  obtain rfl := CubeGrid.eq_of_side hs
  obtain rfl := hXX.eq
  obtain rfl : Sb' = Sb := funext fun i => Set.ext fun b => hSb i b.1 b.2
  rfl

/-- **The rotation and the boundary field of the cut term** are those of the term, with the rotation cut to `W`, on a lattice whose size is written differently. -/
theorem cut_args_cast {geo : BoundaryGeometry π} {Sb : ℕ → Set (Fin 4 × Site n)} {rb : BoundaryRadii} (hρ : rb.IsValid j) (hS : ∀ i, 1 ≤ i → i ≤ j → ∀ b ∈ Sb i, b.2 ∈ W ∧ b.2 + geo.bondLength i • unit n b.1 ∈ W)
    (e : n = n') (hY : Y' = (B.support X).image (Site.cast e)) (π' : CubeGrid n') (hs : π'.side = π.side) {X' : Finset π'.Idx} (hXX : SameCubes e π' X X') {W' : Finset (Site n')}
    (hW : ∀ x, x.cast e ∈ W' ↔ x ∈ W) {Sb' : ℕ → Set (Fin 4 × Site n')} (hSb : ∀ i μ x, (μ, x.cast e) ∈ Sb' i ↔ (μ, x) ∈ Sb i) {Ω' : ℕ → Finset (Site n')} {r : Site n' → GLN} {h : Fin j → Form1 N n'}
    (hr : IsRotation G Ω' rb j (((B.cut W).castGrid e π' hs).support X') r)
    (hh : IsBoundaryField G rb j (((geo.cut W).castGrid e π' hs).boundaryBondsIn Sb' (((B.cut W).castGrid e π' hs).support X')) h) :
    IsRotation G Ω' rb j Y' (cutRot W' r) ∧ IsBoundaryField G rb j ((geo.castGrid e π' hs).boundaryBondsIn Sb' Y') h := by
  subst e
  obtain rfl := CubeGrid.eq_of_side hs
  obtain rfl := hXX.eq
  obtain rfl : W' = W := Finset.ext fun x => hW x
  obtain rfl : Y' = B.support X' := hY.trans Finset.image_id
  obtain rfl : Sb' = Sb := funext fun i => Set.ext fun b => hSb i b.1 b.2
  exact ⟨IsRotation.cutRot hρ hr, fun i μ x hx => hh i μ x ((Set.ext_iff.1 (BoundaryGeometry.boundaryBondsIn_cut (hS (i + 1) (Nat.succ_pos _) i.2) (B.support X')) (μ, x)).2 hx)⟩

end Transport

variable [CompactSpace G.carrier] {C : CubeSystem} {H : HistoryTests C G} {n : ℕ} {hk : n < C.k} {eM₁ R₂ : ℕ}
  {t : CoreTerm C G n} {σ : t.label.StepChoice hk} {S : H.BoundaryChangeStep eM₁ R₂ σ} {hj : n + 1 ≤ S.seqDom.k} {c : DensityConstants C G}

/-- **A pair with the domains of a sequence is separated**: a point within `3a_{i+1}` of `Ω_{i+1}` lies in `Ω_i`, since `RM ≥ 3L`. -/
theorem PairData.IsSeparated.of_seq {S : SeqDom} {RM : ℝ} (hRM : 3 * (S.L : ℝ) ≤ RM) {P : PairData S N} {j : ℕ} (hj : j ≤ S.k) (hPj : P.j = j) {Ω : ℕ → Set (Tor (ellT S.L S.mT))}
    (hΩ : ∀ l ≤ j, P.Ω l = Ω l) (h0 : Ω 0 = univ) (hsep : ∀ i, 1 ≤ i → i < S.k → (Ω i)ᶜ.Nonempty → (Ω (i + 1)).Nonempty → RM * sp S.L S.k i < setDist (Ω i)ᶜ (Ω (i + 1))) :
    P.IsSeparated := by
  refine ⟨(hΩ 0 (Nat.zero_le _)).trans h0, fun i hi y hy z hz => ?_⟩
  rw [hPj] at hi
  rw [hΩ _ hi] at hy
  rw [hΩ _ hi.le]
  rcases Nat.eq_zero_or_pos i with rfl | h1
  · rw [h0]
    exact mem_univ z
  · by_contra h2
    have h3 := (hsep i h1 (hi.trans_le hj) ⟨z, h2⟩ ⟨y, hy⟩).trans_le ((setDist_le h2 hy).trans_eq (dist_comm z y))
    have h4 : sp S.L S.k (i + 1) = S.L * sp S.L S.k i := sp_succ _ _ _
    have h5 := mul_le_mul_of_nonneg_right hRM (Lattices.sp_pos S.Lpos (k := S.k) i).le
    rw [h4] at hz
    linarith only [hz, h3, h5]

namespace HistoryTests.BoundaryChangeStep

/-- **The clause on the domain of the new boundary terms** (Core, `thm:step-density`(iii)): a family with the shape of boundary terms and the criterion of its parts for the domain is defined at the moved pairs
with the label of the step, at the fluctuation fields of the class `𝔉`, if the joined pairs lie in the sets of pairs which the parts ask for (`h𝒬P`, `h𝒬sP`), and if the parts are defined at the arguments with a
representative which has the bounds of a step and near which the old terms are defined (`h𝒜`, `h𝒟`). -/
theorem isDefined_newFamilyData {R₁ : ℕ} [NeZero R₁] {D₀ : DomainSeq C.toScales C.eM C.eM_le_mT R₁} {hG : G.LieInput} {Q : PairSetting hG D₀.toSeqDom} {ρ : StepRadii} {𝓡 : Set (Root D₀.toSeqDom N)} {Da : ℕ}
    {θmv τ : ℕ → ℝ} {𝔉 : Set (ScaleForms N (SequenceAverages.N0 D₀.toSeqDom))} (hle : G.carrier ≤ G.complexified) (hρ : ρ.IsValid N C.L)
    -- the family
    {B : BoundaryFamily N (C.pi (n + 1) hk) (n + 1) t.Pending} {𝒟s : Set (Finset (C.pi (n + 1) hk).Idx)} {𝔘 : (X : Finset (C.pi (n + 1) hk).Idx) → Set (PairOn N (B.support X))}
    {adm : Finset (C.pi (n + 1) hk).Idx → Set (Site C.size → GLN)} {X : Finset (C.pi (n + 1) hk).Idx} {k : ℕ}
    (hB : B.IsBoundaryShape G 𝒟s 𝔘 ((t.label.step σ S.hLR).rotationLayers (n + 1) hk) ⟨c.rotationRadius, 1, c.boundaryFieldRadius⟩ ((t.label.step σ S.hLR).boundaryGeometry (n + 1) hk)
      (t.formation.step hk σ S.hLR).boundaryBonds adm)
    (hO : B.HasOpenDomains G 𝒟s ((t.label.step σ S.hLR).rotationLayers (n + 1) hk) ⟨c.rotationRadius, 1, c.boundaryFieldRadius⟩ ((t.label.step σ S.hLR).boundaryGeometry (n + 1) hk)
      (t.formation.step hk σ S.hLR).boundaryBonds adm) (hX : X ∈ 𝒟s)
    (hF : B.ReadsRotatedFields G 𝒟s fun X => ((t.label.step σ S.hLR).nearRelics (n + 1) ((C.pi (n + 1) hk).unionSites (enlargeIter B.width X))).biUnion C.relicAnchors)
    (hR : B.ReadsOn 𝒟s (t.label.step σ S.hLR).support) (hw : B.width = 0) (hkr : B.range = k)
    (hadm : adm X = (t.label.step σ S.hLR).anchorRotations N (n + 1) ((C.pi (n + 1) hk).unionSites (enlargeIter B.width X)) fun m => 1 * (C.anchorConst * c.collection.ρ₂ m) * 2⁻¹ ^ (n + 1 - m))
    -- the sets of the parts
    {𝒬 : Set (PairOn N (B.support X))} (h𝒬 : TermPairSet G (t.label.step σ S.hLR).support 𝒬) {𝒬s : Set (PairOn N (S.termSites k X))} (h𝒬s : TermPairSet G S.labelSites 𝒬s)
    (hY : S.termSites k X = (B.support X).image (Site.cast (t.label.step σ S.hLR).toDomainSeq.size_eq_N0))
    {𝒜 : ScaleForms N (SequenceAverages.N0 S.seqDom) → t.Pending → Set (BdArgs N (SequenceAverages.N0 S.seqDom) (n + 1) (S.termSites k X))}
    (hcrit : ∀ F p (s : BdArgs N C.size (n + 1) (B.support X)), s.2.1 ∈ adm X → IsRotation G ((t.label.step σ S.hLR).rotationLayers (n + 1) hk) ⟨c.rotationRadius, 1, c.boundaryFieldRadius⟩ (n + 1) (B.support X) s.2.1 →
      IsBoundaryField G ⟨c.rotationRadius, 1, c.boundaryFieldRadius⟩ (n + 1) (((t.label.step σ S.hLR).boundaryGeometry (n + 1) hk).boundaryBondsIn (t.formation.step hk σ S.hLR).boundaryBonds (B.support X)) s.2.2 →
      (∀ u : Site C.size → GLN, (∀ x, u x ∈ G.carrier) → u * s.2.1 ∈ adm X → (s.gauge u).normal (t.label.step σ S.hLR).support
        (BoundaryFamily.readBonds ((t.label.step σ S.hLR).boundaryGeometry (n + 1) hk) (t.formation.step hk σ S.hLR).boundaryBonds 0 k X) ∈ castArgs (t.label.step σ S.hLR).toDomainSeq.size_eq_N0 hY 𝒬 𝒜 (cutForms (n + 1) F) p) →
      (∀ u : Site C.size → GLN, (∀ x, u x ∈ G.carrier) → u * s.2.1 ∈ adm X → (s.conj.gauge u).normal (t.label.step σ S.hLR).support
        (BoundaryFamily.readBonds ((t.label.step σ S.hLR).boundaryGeometry (n + 1) hk) (t.formation.step hk σ S.hLR).boundaryBonds 0 k X) ∈ castArgs (t.label.step σ S.hLR).toDomainSeq.size_eq_N0 hY 𝒬 𝒜 (cutForms (n + 1) (conjForms F)) p) →
          s ∈ B.domain X F p)
    -- the joined pairs in the sets of pairs
    (h𝒬P : ∀ {P : PairData D₀.toSeqDom N} {F : BaseForms N D₀.toSeqDom}, JoinedToReal G (formedSet Q ρ 𝓡 .strict) (P, F) → P.j = n + 1 → (∀ l ≤ n + 1, P.Ω l = S.seqDom.Ω l) →
      P.X = C.toScales.toTorus (S.termSet k X) → IsRegularIn hG S.seqDom τ P.j P.Ω (S.newMargin k X) P.U → pairRestrict (B.support X) ((fun μ x => P.Ub μ (x.cast (t.label.step σ S.hLR).toDomainSeq.size_eq_N0)), fun μ x => P.J μ (x.cast (t.label.step σ S.hLR).toDomainSeq.size_eq_N0)) ∈ 𝒬 ∧
        pairRestrict (S.termSites k X) (P.Ub, P.J) ∈ 𝒬s)
    -- the arguments of the parts
    {Λ : Finset (C.r (n + 1) hk).Idx} (hΛ : σ.newΛ = Λ) {mw : ℕ} {hmw : mw ≤ (oldSeq S.seqDom n).mM} {hC : RetainedBaseCells (oldSeq S.seqDom n) mw} {θ t₀ ν₁ γ₀ : ℝ} (hθ : 0 ≤ θ)
    (hθr : ∀ m, 1 ≤ m → n ≤ m → m ≤ n + 1 → c.rotationRadius m ≤ θ) (hτ : ∀ l ≤ n + 1, τ l ≤ t₀) (hν : ∀ l ≤ n + 1, ρ.ρ₁ l ≤ ν₁) (hγ₀ : ∀ l ≤ n + 1, ρ.ρ₀ l / ρ.CJ ≤ γ₀) (hν1 : ν₁ < 1 / 1024)
    {𝒟 : ScaleForms N (SequenceAverages.N0 S.seqDom) → t.Pending → Set (RepArgs N (SequenceAverages.N0 S.seqDom) (n + 1))}
    (h𝒜 : ∀ fl ∈ 𝔉, (∀ l μ x, fl l μ x ∈ G.lie) → ∀ p, ∀ a ∈ stepDat hG S.seqDom (Y := S.termSites k X) S.labelSites (S.fieldZone k X) (S.formZone k X) Q.βd t₀ (2 * ν₁) γ₀ (1 + θ) (S.outerRecs Λ hmw hC)
      (fun l => 2 * c.boundaryFieldRadius (l + 1)) (𝒟 fl p), a.1 ∈ 𝒬s → a ∈ 𝒜 (cutForms (n + 1) fl) p)
    (h𝒟 : ∀ fl ∈ 𝔉, (∀ l μ x, fl l μ x ∈ G.lie) → ∀ p {P : PairData D₀.toSeqDom N} {F : BaseForms N D₀.toSeqDom}, JoinedToReal G (formedSet Q ρ 𝓡 .strict) (P, F) → P.j = n + 1 →
      (∀ l ≤ n + 1, P.Ω l = S.seqDom.Ω l) → P.X = C.toScales.toTorus (S.termSet k X) → IsRegularIn hG S.seqDom τ P.j P.Ω (S.newMargin k X) P.U →
      IsGoodAt (S := S.seqDom) (R' := D₀.toSeqDom.R) (hR' := D₀.toSeqDom.one_le_R) (Ω' := D₀.toSeqDom.Ω) (h0 := D₀.toSeqDom.Ω_zero) (h1 := D₀.toSeqDom.Ω_succ) (h2 := D₀.toSeqDom.Ω_top)
        (h3 := D₀.toSeqDom.cubes) (h4 := D₀.toSeqDom.sep) Q (𝒟 fl p) (S.termSites k X) S.labelSites (S.readRecs (t.formation.step hk σ S.hLR).boundaryBonds k X) (S.fieldZone k X) (S.formZone k X) t₀ ν₁ γ₀
        ((t.newFamilyData σ S.hLR B X).lay (t.label.step σ S.hLR).toDomainSeq) ⟨c.rotationRadius, 1, c.boundaryFieldRadius⟩
        ((((t.label.step σ S.hLR).boundaryGeometry (n + 1) hk).castGrid (t.label.step σ S.hLR).toDomainSeq.size_eq_N0 (stepGrid S.seqDom hj) rfl).boundaryBondsIn
          ((t.newFamilyData σ S.hLR B X).bds (t.label.step σ S.hLR).toDomainSeq) (S.termSites k X))
        {r | (fun x : Site C.size => r (x.cast (t.label.step σ S.hLR).toDomainSeq.size_eq_N0)) ∈ adm X} P F) :
    (t.newFamilyData σ S.hLR B X).IsDefined D₀ c Q ρ 𝓡 Da θmv τ 𝔉 (t.label.step σ S.hLR).Ω (n + 1) 1 := by
  have hcast : ∀ x : Site C.size, (x.cast (t.label.step σ S.hLR).toDomainSeq.size_eq_N0).cast (t.label.step σ S.hLR).toDomainSeq.size_eq_N0.symm = x := fun x => Site.cast_cast_symm _ x
  have himg : ∀ (A : Finset (Site C.size)) (x : Site C.size), x.cast (t.label.step σ S.hLR).toDomainSeq.size_eq_N0 ∈ (A.image (Site.cast (t.label.step σ S.hLR).toDomainSeq.size_eq_N0) : Finset (Site (SequenceAverages.N0 S.seqDom))) ↔ x ∈ A := fun A x =>
    ⟨fun hx => by
      obtain ⟨y, hy, he⟩ := Finset.mem_image.1 hx
      have := congrArg (Site.cast (t.label.step σ S.hLR).toDomainSeq.size_eq_N0.symm) he
      simp only [hcast] at this
      exact this ▸ hy, fun hx => Finset.mem_image_of_mem _ hx⟩
  have hSb : ∀ l μ (x : Site C.size), (μ, x.cast (t.label.step σ S.hLR).toDomainSeq.size_eq_N0) ∈ (t.newFamilyData σ S.hLR B X).bds (t.label.step σ S.hLR).toDomainSeq l ↔ (μ, x) ∈ (t.formation.step hk σ S.hLR).boundaryBonds l := fun l μ x => by
    change (μ, (x.cast (t.label.step σ S.hLR).toDomainSeq.size_eq_N0).cast (t.label.step σ S.hLR).toDomainSeq.size_eq_N0.symm) ∈ (t.formation.step hk σ S.hLR).boundaryBonds l ↔ _
    rw [hcast]
  have hXX : SameCubes (π := C.pi (n + 1) hk) (t.label.step σ S.hLR).toDomainSeq.size_eq_N0 (stepGrid S.seqDom hj) X X := TermAction.sameCubes_grid (t.label.step σ S.hLR).toDomainSeq hj ⟨Fin.last (n + 1), X⟩
  have hS : ∀ i, 1 ≤ i → i ≤ n + 1 → ∀ b ∈ (t.formation.step hk σ S.hLR).boundaryBonds i, b.2 ∈ (t.label.step σ S.hLR).support ∧ b.2 + ((t.label.step σ S.hLR).boundaryGeometry (n + 1) hk).bondLength i • unit _ b.1 ∈ (t.label.step σ S.hLR).support :=
    fun i _ _ b hb => (t.formation.step hk σ S.hLR).ends_mem_support hb
  have hBs : B.support X = (t.label.step σ S.hLR).boundarySupport (n + 1) hk 0 k X := by
    rw [hB.support_eq X hX, hw, hkr]
    rfl
  have hnum : ∀ m : ℕ, 0 ≤ 1 * (C.anchorConst * c.collection.ρ₂ m) * (2⁻¹ : ℝ) ^ (n + 1 - m) := fun m =>
    mul_nonneg (mul_nonneg zero_le_one (mul_nonneg C.anchorConst_pos.le (c.collection.ρ₂_pos m).le)) (by positivity)
  -- the rotations which are close to `1` at the anchors in the support of the label
  have hrot : ∀ r ∈ (t.newFamilyData σ S.hLR B X).rot (t.label.step σ S.hLR).toDomainSeq c 1, cutRot S.labelSites r ∈ {r | (fun x : Site C.size => r (x.cast (t.label.step σ S.hLR).toDomainSeq.size_eq_N0)) ∈ adm X} := fun r hr => by
    change (fun x : Site C.size => cutRot S.labelSites r (x.cast (t.label.step σ S.hLR).toDomainSeq.size_eq_N0)) ∈ adm X
    rw [hadm]
    intro q hq y hy
    by_cases hyW : y ∈ (t.label.step σ S.hLR).support
    · have h1 := hr q hq y hy hyW
      rwa [← cutRot_of_mem (W := S.labelSites) (r := r) ((himg _ y).2 hyW)] at h1
    · have h1 : cutRot S.labelSites r (y.cast (t.label.step σ S.hLR).toDomainSeq.size_eq_N0) = 1 := ite_eq_right fun h => hyW ((himg _ y).1 h)
      show AnchorBound (cutRot S.labelSites r (y.cast (t.label.step σ S.hLR).toDomainSeq.size_eq_N0)) _
      rw [h1]
      exact anchorBound_one (hnum q.1)
  constructor
  · -- the shape
    have hA : ((t.label.step σ S.hLR).nearRelics (n + 1) ((C.pi (n + 1) hk).unionSites (enlargeIter B.width X))).biUnion C.relicAnchors ⊆ B.support X := by
      rw [hB.support_eq X hX]
      exact Finset.biUnion_subset.2 fun q hq => (t.label.step σ S.hLR).relicAnchors_subset_boundarySupport hq
    have k1 := BoundaryFamily.IsBoundaryShape.hasShapeAt_cut (W := (t.label.step σ S.hLR).support) hB hO hX hF hA hR hS
    refine ((k1.castGrid (t.label.step σ S.hLR).toDomainSeq.size_eq_N0 (stepGrid S.seqDom hj) rfl hXX (fun l x => himg _ x) (fun l μ x => hSb l μ x)
      (ad' := {r | (fun x : Site C.size => r (x.cast (t.label.step σ S.hLR).toDomainSeq.size_eq_N0)) ∈ cutRot (t.label.step σ S.hLR).support ⁻¹' adm X}) (fun r => Iff.rfl) (fun x => himg _ x)).onRotations hle
        (fun i _ _ => ⟨subset_rfl, subset_rfl⟩)).mono fun r hr => ?_
    have h1 := hrot r hr
    have h2 : (fun x : Site C.size => cutRot S.labelSites r (x.cast (t.label.step σ S.hLR).toDomainSeq.size_eq_N0)) = cutRot (t.label.step σ S.hLR).support fun x => r (x.cast (t.label.step σ S.hLR).toDomainSeq.size_eq_N0) := funext fun x => by
      unfold cutRot
      exact if_congr (himg _ x) rfl rfl
    change cutRot (t.label.step σ S.hLR).support (fun x => r (x.cast (t.label.step σ S.hLR).toDomainSeq.size_eq_N0)) ∈ adm X
    rw [← h2]
    exact h1
  · -- the domain
    intro fl hf𝔉 hfl p n' _ P Ω hΩ 𝔄 hJ _ _ hreg r h hr hrad hh
    have himg' : ∀ (A : Finset (Site C.size)) (y : Site (SequenceAverages.N0 S.seqDom)), y ∈ (A.image (Site.cast (t.label.step σ S.hLR).toDomainSeq.size_eq_N0) : Finset (Site (SequenceAverages.N0 S.seqDom))) ↔ y.cast (t.label.step σ S.hLR).toDomainSeq.size_eq_N0.symm ∈ A := fun A y => by
      obtain ⟨x, rfl⟩ := Site.cast_surjective (t.label.step σ S.hLR).toDomainSeq.size_eq_N0 y
      rw [himg, hcast]
    have hbd : BoundaryFamily.readBonds (((t.label.step σ S.hLR).boundaryGeometry (n + 1) hk).castGrid (t.label.step σ S.hLR).toDomainSeq.size_eq_N0 (stepGrid S.seqDom hj) rfl) ((t.newFamilyData σ S.hLR B X).bds (t.label.step σ S.hLR).toDomainSeq) 0 k X = S.readRecs (t.formation.step hk σ S.hLR).boundaryBonds k X := funext fun l =>
      castGrid_readBonds (j := n + 1) (t.label.step σ S.hLR).toDomainSeq.size_eq_N0 (stepGrid S.seqDom hj) rfl hXX hSb l
    have hPX : (t.newFamilyData σ S.hLR B X).supp (t.label.step σ S.hLR).toDomainSeq = C.toScales.toTorus (S.termSet k X) := by
      change C.toScales.toTorus (B.support X ∩ (t.label.step σ S.hLR).support) = _
      rw [hBs]
      rfl
    have hmar : (t.newFamilyData σ S.hLR B X).margin (t.label.step σ S.hLR).toDomainSeq = S.newMargin k X := by
      change extSet S.seqDom (C.toScales.toTorus (B.support X)) _ ∩ _ = _
      rw [hBs]
      rfl
    have hreg' : IsRegularIn hG S.seqDom τ (n + 1) Ω (S.newMargin k X) P.U := hmar ▸ ⟨hreg.plaq, hreg.current⟩
    have hPs : (P.move hG (n + 1) Ω ((t.newFamilyData σ S.hLR B X).supp (t.label.step σ S.hLR).toDomainSeq) 𝔄 0).X = C.toScales.toTorus (S.termSet k X) := hPX
    obtain ⟨k1, k2⟩ := cut_args_cast (B := B) (geo := ((t.label.step σ S.hLR).boundaryGeometry (n + 1) hk)) hB.radii_valid hS (t.label.step σ S.hLR).toDomainSeq.size_eq_N0 hY (stepGrid S.seqDom hj) rfl hXX (himg _) hSb hr hh
    obtain ⟨g1, g2⟩ := castGrid_support_reach (geo := ((t.label.step σ S.hLR).boundaryGeometry (n + 1) hk)) (w := 0) (k := k) (t.label.step σ S.hLR).toDomainSeq.size_eq_N0 hY hBs (fun A hA => (t.label.step σ S.hLR).subset_boundarySupport_of_mem_boundaryFieldReach hA) (stepGrid S.seqDom hj) rfl hXX
    have h' : ∀ x ∈ B.support X, x.cast (t.label.step σ S.hLR).toDomainSeq.size_eq_N0 ∈ S.termSites k X := fun x hx => hY ▸ Finset.mem_image_of_mem _ hx
    -- the family on the lattice of the step
    let B' : BoundaryFamily N (stepGrid S.seqDom hj) (n + 1) t.Pending :=
      ⟨0, k, fun _ => S.termSites k X, fun _ F p => {a | pullArgs (t.label.step σ S.hLR).toDomainSeq.size_eq_N0 h' a ∈ B.domain X (fun l => Form1.cast (t.label.step σ S.hLR).toDomainSeq.size_eq_N0.symm (F l)) p}, fun _ _ _ _ _ _ => 0⟩
    refine ⟨(hR.mem_castGrid_cut hX (t.label.step σ S.hLR).toDomainSeq.size_eq_N0 (stepGrid S.seqDom hj) rfl hXX (himg _) hY ((P.move hG (n + 1) Ω ((t.newFamilyData σ S.hLR B X).supp (t.label.step σ S.hLR).toDomainSeq) 𝔄 0).Ub, (P.move hG (n + 1) Ω ((t.newFamilyData σ S.hLR B X).supp (t.label.step σ S.hLR).toDomainSeq) 𝔄 0).J) fl p r h).2 ?_, hr⟩
    have hΩ' : ∀ l ≤ n + 1, Ω l = S.seqDom.Ω l := hΩ
    refine mem_domain_of_joined (S := S.seqDom) (R' := D₀.toSeqDom.R) (hR' := D₀.toSeqDom.one_le_R) (Ω' := D₀.toSeqDom.Ω) (h0 := D₀.toSeqDom.Ω_zero) (h1 := D₀.toSeqDom.Ω_succ)
      (h2 := D₀.toSeqDom.Ω_top) (h3 := D₀.toSeqDom.cubes) (h4 := D₀.toSeqDom.sep) (geo := ((t.label.step σ S.hLR).boundaryGeometry (n + 1) hk).castGrid (t.label.step σ S.hLR).toDomainSeq.size_eq_N0 (stepGrid S.seqDom hj) rfl) (Sb := (t.newFamilyData σ S.hLR B X).bds (t.label.step σ S.hLR).toDomainSeq) (w := 0) (k := k) (B := B')
      (W := S.labelSites) (Ωb := (t.newFamilyData σ S.hLR B X).lay (t.label.step σ S.hLR).toDomainSeq) (rb := ⟨c.rotationRadius, 1, c.boundaryFieldRadius⟩)
      (adm := fun _ => {r | (fun x : Site C.size => r (x.cast (t.label.step σ S.hLR).toDomainSeq.size_eq_N0)) ∈ adm X}) (X := X) (Bo := S.outerRecs Λ hmw hC) (Yt := S.fieldZone k X) (Ys := S.formZone k X) (t₀ := t₀) (ν₁ := ν₁) (γ₀ := γ₀) (θ := θ)
      (𝒟 := 𝒟 fl p) (𝒬 := {q | (pullArgs (j := 0) (t.label.step σ S.hLR).toDomainSeq.size_eq_N0 h' (q, 1, 0)).1 ∈ 𝒬} ∩ 𝒬s) (𝒜 := fun F p => {a | (pullArgs (t.label.step σ S.hLR).toDomainSeq.size_eq_N0 h' a).1 ∈ 𝒬 ∧ a ∈ 𝒜 F p})
      hle hρ hJ g1 ?_ (hreg'.mono le_rfl (fun _ _ => subset_rfl) fieldZone_subset) hB.radii_valid g2 hθ ?_ hfl ?_ ((h𝒬.cast (t.label.step σ S.hLR).toDomainSeq.size_eq_N0 hY (himg _) h').inter h𝒬s) ?_ ?_ ?_ ?_ (hrot r hrad) k1 k2
    · change IsReadBy S.seqDom ρ τ (n + 1) Ω ((t.newFamilyData σ S.hLR B X).supp (t.label.step σ S.hLR).toDomainSeq) (S.termSites k X) S.labelSites (S.fieldZone k X) (S.formZone k X) t₀ ν₁ γ₀
      rw [hPX]
      exact isReadBy_termZones hΩ' hτ hν hγ₀ hν1
    · intro l e he _
      obtain ⟨m, m1, m2, m3, m4, m5⟩ := outerRecs_layer hΛ he
      exact ⟨m, m1, m3, m4.imp_left (himg' _ _).2, fun hm => m5 ((himg' _ _).1 hm), hθr m m1 m2 m3⟩
    · exact fun F p a h1 h2 h3 h4 h5 => criterion_cast (t.label.step σ S.hLR).toDomainSeq.size_eq_N0 hY hcrit (stepGrid S.seqDom hj) rfl hXX (himg _) (fun l x => himg _ x) hSb (fun _ => Iff.rfl) h' F p a h1 h2 h3 h4 h5
    · intro P' F' hP' e1 e2 e3 e4
      refine h𝒬P hP' e1 (fun l hl => (congrFun e2 l).trans (hΩ' l hl)) (e3.trans hPX) ?_
      rw [e1, e2, e4]
      exact hreg'
    · exact fun a ha hq => ⟨hq.1, h𝒜 fl hf𝔉 hfl p a ha hq.2⟩
    · intro P' F' hP' e1 e2 e3 e4
      rw [hbd]
      refine h𝒟 fl hf𝔉 hfl p hP' e1 (fun l hl => (congrFun e2 l).trans (hΩ' l hl)) (e3.trans hPX) ?_
      rw [e1, e2, e4]
      exact hreg'
    · intro r' hr'
      change (fun x : Site C.size => ConjAlgebra.conjU (r' (x.cast (t.label.step σ S.hLR).toDomainSeq.size_eq_N0))) ∈ adm X
      have h1 : (fun x : Site C.size => r' (x.cast (t.label.step σ S.hLR).toDomainSeq.size_eq_N0)) ∈ adm X := hr'
      rw [hadm] at h1 ⊢
      exact Label.conj_mem_anchorRotations h1

/-- **The bonds of the boundary fields of an old term** with both ends in one of the pieces of the support of the new term are read by the new term. -/
theorem mem_readRecs_of_old {X : Finset (C.pi (n + 1) hk).Idx} {k : ℕ} (l : Fin (n + 1)) (μ : Fin 4) (x : Site C.size) (hb : (μ, x) ∈ t.formation.boundaryBonds (l + 1))
    (hA : ∃ A ∈ (t.label.step σ S.hLR).boundaryFieldReach (n + 1) hk 0 k X, x ∈ A ∧ x + C.L ^ (l : ℕ) • unit _ μ ∈ A) :
    (μ, x.cast (t.label.step σ S.hLR).toDomainSeq.size_eq_N0) ∈ S.readRecs (t.formation.step hk σ S.hLR).boundaryBonds k X l := by
  change (μ, (x.cast (t.label.step σ S.hLR).toDomainSeq.size_eq_N0).cast (t.label.step σ S.hLR).toDomainSeq.size_eq_N0.symm) ∈ ((t.label.step σ S.hLR).boundaryGeometry (n + 1) hk).reachBondsIn (t.formation.step hk σ S.hLR).boundaryBonds 0 k X (l + 1)
  rw [Site.cast_cast_symm]
  have hl : (l : ℕ) + 1 ≠ n + 1 := fun e => by
    rw [Label.Formation.boundaryBonds_of_lt t.formation (e.symm ▸ Nat.lt_succ_self n : n < (l : ℕ) + 1)] at hb
    exact hb
  obtain ⟨A, hA, h1, h2⟩ := hA
  refine (BoundaryGeometry.mem_reachBondsIn _).2 ⟨A, hA, ?_, h1, h2⟩
  rw [Label.Formation.boundaryBonds_step_of_ne t.formation hk σ S.hLR hl]
  exact hb

omit [CompactSpace G.carrier] in
/-- **The bonds which the new term reads** are bonds of the boundary fields with both ends in its support. -/
theorem readRecs_subset {X : Finset (C.pi (n + 1) hk).Idx} {k : ℕ} {B : BoundaryFamily N (C.pi (n + 1) hk) (n + 1) t.Pending} (l : Fin (n + 1)) :
    S.readRecs (t.formation.step hk σ S.hLR).boundaryBonds k X l ⊆
      (((t.label.step σ S.hLR).boundaryGeometry (n + 1) hk).castGrid (t.label.step σ S.hLR).toDomainSeq.size_eq_N0 (stepGrid S.seqDom hj) rfl).boundaryBondsIn ((t.newFamilyData σ S.hLR B X).bds (t.label.step σ S.hLR).toDomainSeq)
        (S.termSites k X) (l + 1) := by
  have hSb : ∀ l μ (x : Site C.size), (μ, x.cast (t.label.step σ S.hLR).toDomainSeq.size_eq_N0) ∈ (t.newFamilyData σ S.hLR B X).bds (t.label.step σ S.hLR).toDomainSeq l ↔ (μ, x) ∈ (t.formation.step hk σ S.hLR).boundaryBonds l := fun l μ x => by
    change (μ, (x.cast (t.label.step σ S.hLR).toDomainSeq.size_eq_N0).cast (t.label.step σ S.hLR).toDomainSeq.size_eq_N0.symm) ∈ (t.formation.step hk σ S.hLR).boundaryBonds l ↔ _
    rw [Site.cast_cast_symm]
  have hXX : SameCubes (π := C.pi (n + 1) hk) (t.label.step σ S.hLR).toDomainSeq.size_eq_N0 (stepGrid S.seqDom hj) X X := TermAction.sameCubes_grid (t.label.step σ S.hLR).toDomainSeq hj ⟨Fin.last (n + 1), X⟩
  obtain ⟨g1, g2⟩ := castGrid_support_reach (geo := (t.label.step σ S.hLR).boundaryGeometry (n + 1) hk) (w := 0) (k := k) (t.label.step σ S.hLR).toDomainSeq.size_eq_N0 (Y' := S.termSites k X) rfl rfl
    (fun A hA => (t.label.step σ S.hLR).subset_boundarySupport_of_mem_boundaryFieldReach hA) (stepGrid S.seqDom hj) rfl hXX
  intro e he
  have h1 := (Set.ext_iff.1 (castGrid_readBonds (geo := (t.label.step σ S.hLR).boundaryGeometry (n + 1) hk) (w := 0) (k := k) (j := n + 1) (t.label.step σ S.hLR).toDomainSeq.size_eq_N0 (stepGrid S.seqDom hj) rfl hXX hSb l) e).2 he
  obtain ⟨A, hA, heA⟩ := mem_iUnion₂.1 h1
  rw [g1]
  exact BoundaryGeometry.boundaryBondsIn_mono _ _ (g2 A hA) _ heA

omit [CompactSpace G.carrier] in
/-- **A pair of the new term is separated.** -/
theorem isSeparated_of_seqDom {R₁ : ℕ} [NeZero R₁] {D₀ : DomainSeq C.toScales C.eM C.eM_le_mT R₁} {P : PairData D₀.toSeqDom N} (hj : n + 1 ≤ S.seqDom.k) (hPj : P.j = n + 1) (hPΩ : ∀ l ≤ n + 1, P.Ω l = S.seqDom.Ω l)
    (hRM : 3 * (C.L : ℝ) ≤ ((S.seqDom.R * C.L ^ C.eM : ℕ) : ℝ)) : P.IsSeparated :=
  PairData.IsSeparated.of_seq (S := D₀.toSeqDom) hRM hj hPj hPΩ S.seqDom.Ω_zero S.seqDom.sep

end HistoryTests.BoundaryChangeStep

end CoreLean.WilsonLoop

end
