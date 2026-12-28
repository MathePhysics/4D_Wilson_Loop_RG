module

public import CoreLean.WilsonLoop.Core.StepRegularPolymers
public import CoreLean.WilsonLoop.Core.StepVanishing

@[expose] public section

/-!
# The boundary terms of a step vanish away from the large fields

Core, the proof of `thm:step-density`, "The boundary terms vanish away from `Z_{n+1}`", for a polymer `X` in `Λ^{∼-1}`:

* `HistoryTests.BoundaryChangeStep.dataOf_eq_zero_of_mem_nearX`: the outer field vanishes on the set where the mean `ã` and the potentials of the tail of the polymers
  in `X` read it, since `(r + R_K)a_{n+1} < MR_{n+1}a_{n+1} - a_n`.
* `HistoryTests.BoundaryChangeStep.exists_stepPolymer_eq_regular`: `P(X)` is the sum of the new regular terms over the points of `X` and the rest `𝖤^ã(X) - 𝖤(X)`, which
  is the new term `𝐑^{(n+1)}(X)` by `FluctStep.innerE_eq_E_add_createdTerm`.
-/

open Finset MeasureTheory
open scoped Classical Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean

namespace WilsonLoop

open Lattices Blocks SeqDom SequenceAverages SequenceIndex WalkBridge WalkLocal PartitionUnity MultiscaleAverages RetainedGauge RetainedUnit
  RetainedVariational RetainedSmallField GaugeGroup GaugeGroup.LieSpace WalkFamilies Cubes CubeGrid DomainSeq
open WalkFamilies.ActStep

variable {N : ℕ} [NeZero N] {G : GaugeGroup N} [CompactSpace G.carrier] {C : CubeSystem} {H : HistoryTests C G} {n : ℕ} {hk : n < C.k} {eM₁ R₂ : ℕ}
  {ℓ : Label C n} {σ : ℓ.StepChoice hk} {S : H.BoundaryChangeStep eM₁ R₂ σ} {Λ : Finset (C.r (n + 1) hk).Idx}

namespace HistoryTests.BoundaryChangeStep

section Mean

variable {rM : ℝ} {F : ActNums} {hj : n + 1 ≤ S.seqDom.k} {mw : ℕ} {hmw : mw ≤ (oldSeq S.seqDom n).mM} {hC : RetainedBaseCells (oldSeq S.seqDom n) mw} {γ CD : ℝ}
  {ΩD : Set (Tor (ellT S.seqDom.L S.seqDom.mT))} [Fact (S.seqDom.IsWide ΩD)] (A : ActStep S.P.hG rM F hj hmw hC ΩD γ CD)

/-- A site of the fine lattice in a set of cubes of `π_{n+1}`, as a site of the system of cubes. -/
theorem cast_mem_unionSites_of_mem_gset (hj : n + 1 ≤ S.seqDom.k) {X : Finset (C.pi (n + 1) hk).Idx} {x : Site (SequenceAverages.N0 S.seqDom)}
    (hx : S.seqDom.ef x ∈ gset S.seqDom (n + 1) X) : x.cast (ℓ.step σ S.hLR).toDomainSeq.size_eq_N0.symm ∈ (C.pi (n + 1) hk).unionSites X := by
  obtain ⟨z, rfl⟩ := Site.cast_surjective (ℓ.step σ S.hLR).toDomainSeq.size_eq_N0 x
  have h2 : (stepGrid S.seqDom hj).cubeOf (z.cast (ℓ.step σ S.hLR).toDomainSeq.size_eq_N0) ∈ (X : Finset (stepGrid S.seqDom hj).Idx) := (ef_mem_gset_iff hj).1 hx
  rw [Site.cast_cast_symm]
  exact mem_unionSites.2 ((iff_of_eq (congrArg (· ∈ X) (cubeOf_stepGrid (ℓ.step σ S.hLR).toDomainSeq hk z))).1 h2)

/-- **The outer field vanishes where the mean of the polymers in `X` reads it** (Core, the proof of `thm:step-density`): for a set `X` of cubes in `Λ^{∼-1}` and a
radius `r + R_K` smaller by one than the side of the cubes of `𝗋_{n+1}`, in units of `a_n`. -/
theorem dataOf_eq_zero_of_mem_nearX (hΛ : Λ ⊆ Cubes.shrink 1 (σ.region : Finset _)) {X : Finset (C.pi (n + 1) hk).Idx}
    (hX : (C.pi (n + 1) hk).unionSites X ⊆ (C.r (n + 1) hk).unionSites (Cubes.shrink 1 Λ)) {Sb : Set (Bd S.seqDom n)} {r : ℝ} {t : ℕ}
    (hr : r + diamC (walkSeq S.seqDom n mw hmw hC) F.RW ≤ t) (ht : t + 1 ≤ C.M * C.R (n + 1) * C.L) (Aout : σ.outerBonds Λ → LieSpace S.P.hG)
    {c : LBond (walkSeq S.seqDom n mw hmw hC)} (hc : cm c ∈ A.nearX Sb r X) : A.dataOf S.size_eq (σ.outerBonds Λ) Aout c = 0 := by
  rcases hc with hc | ⟨b, hb, c₁, he, hc⟩
  · exact dataOf_eq_zero A hΛ Aout (hX (cast_mem_unionSites_of_mem_gset hj hc.1))
  · have h1 : (walkSeq S.seqDom n mw hmw hC).ef (cm c₁) ∈ gset S.seqDom (n + 1) X := by
      have h2 : (walkSeq S.seqDom n mw hmw hC).ef (cm c₁) = levelPoint S.seqDom n b.2 :=
        (BlockFormDirichlet.LayerBump.ef_initialFine (walkSeq S.seqDom n mw hmw hC) c₁).trans (congrArg (fun p => p.2.1) he).symm
      rw [h2]
      exact hb.1.2.1
    refine dataOf_eq_zero_of_dinf A hΛ Aout (hX (cast_mem_unionSites_of_mem_gset hj h1)) (t := t) (not_lt.1 fun h3 => ?_) ?_
    · exact (S.lt_dF_of_lt_dinf h3).not_ge (hc.trans hr)
    · rw [C.r_side, pow_succ', ← mul_assoc (C.M * C.R (n + 1))]
      exact Nat.mul_le_mul_right _ ht

end Mean

omit [NeZero N] [CompactSpace G.carrier] in
/-- A set of cubes of `π_{n+1}` in `Λ` as a set of points of the torus. -/
theorem gset_subset_of_unionSites_subset (hj : n + 1 ≤ S.seqDom.k) {Λ' : Finset (scaleGrid S.seqDom (n + 1)).Idx}
    (hset : ∀ z : Site C.size, C.toScales.emb z ∈ gset S.seqDom (n + 1) Λ' ↔ z ∈ (C.r (n + 1) hk).unionSites Λ) {X : Finset (C.pi (n + 1) hk).Idx}
    (hX : (C.pi (n + 1) hk).unionSites X ⊆ (C.r (n + 1) hk).unionSites Λ) : gset S.seqDom (n + 1) X ⊆ gset S.seqDom (n + 1) Λ' := by
  refine (gset_subset_iff hj).2 fun c hc => ?_
  have h1 : (C.pi (n + 1) hk).centre c ∈ (C.pi (n + 1) hk).unionSites X := mem_unionSites.2 ((iff_of_eq (congrArg (· ∈ X) (cubeOf_centre (g := C.pi (n + 1) hk) c))).2 hc)
  have h2 := (hset _).2 (hX h1)
  have h3 : S.seqDom.ef (((C.pi (n + 1) hk).centre c).cast (ℓ.step σ S.hLR).toDomainSeq.size_eq_N0) = C.toScales.emb ((C.pi (n + 1) hk).centre c) :=
    ((ℓ.step σ S.hLR).toDomainSeq.ef_eq_emb _).trans (congrArg _ (Site.cast_cast_symm _ _))
  rw [← h3] at h2
  have h4 : (stepGrid S.seqDom hj).cubeOf (((C.pi (n + 1) hk).centre c).cast (ℓ.step σ S.hLR).toDomainSeq.size_eq_N0) = c :=
    (cubeOf_stepGrid (ℓ.step σ S.hLR).toDomainSeq hk _).trans (cubeOf_centre (g := C.pi (n + 1) hk) c)
  exact h4 ▸ (ef_mem_gset_iff hj).1 h2

/-- **The polymers `P(X)` away from the large fields** (Core, the proof of `thm:step-density`): for `X` in `Λ^{∼-1}`, `P(X)` is the sum over the points of `X` of the
new regular terms of the step with the region `Λ_{n+1}`, at the restriction of the background, and the number `𝖤^ã(X) - 𝖤(X)`. -/
theorem exists_stepPolymer_eq_regular [ConnectedSpace G.carrier] (hG : G.LieInput) {rG : ℝ} (hrG : G.IsLogRadius rG) (R₀ : SeqDom) (hR₀ : 28 ≤ R₀.L) :
    ∃ c₀ : ℝ, 0 < c₀ ∧ ∃ γ₀ : ℝ, 0 < γ₀ ∧ ∀ {C : CubeSystem} {H : HistoryTests C G} {n : ℕ} {hk : n < C.k} {eM₁ R₂ : ℕ}
      {ℓ : Label C n} {σ : ℓ.StepChoice hk} (S : H.BoundaryChangeStep eM₁ R₂ σ) {Λ : Finset (C.r (n + 1) hk).Idx} (_ : H.cubeTest.r = rG)
      {P₀ : DerivedConstants hG R₀.L} {ν : SettingNumbers} {κ mm B₃ εBF cloc ε₁ : ℝ} {ΩDs : Set (Tor (ellT S.seqDom.L S.seqDom.mT))}
      (hst : S.W.IsStepSupport H.cubeTest.hr hG H.cubeTest.a₀v H.cubeTest.a₁v B₃ εBF cloc (Data.afterStep H.cubeTest.hr n hk S.V S.Vn) ε₁ n ν.mc ν.mw ν.RW
        ΩDs) (hL : C.L = R₀.L) (Q : PairSetting hG S.seqDom) (hQ : Q.HasNumbers P₀ ν κ) (OD : OldTermData S.seqDom n)
      (hNt : IsLeast {m : ℕ | ((C.L : ℝ) ^ m)⁻¹ ≤ mm} OD.Nt) {ρ : RefNumbers} {α₀ α₁ E₀ : ℝ} {𝔫 : FluctNums} {Λ' : Finset (scaleGrid S.seqDom (n + 1)).Idx}
      (hin : IsInner S.seqDom n (gset S.seqDom (n + 1) Λ'))
      {𝒞 : StepCouplings ρ ((hst.toStepGeometry hL Q hQ OD hNt).onRegion (gset S.seqDom (n + 1) Λ') hin) α₀ α₁ E₀}
      (X : FluctStep 𝔫 ((hst.toStepGeometry hL Q hQ OD hNt).onRegion (gset S.seqDom (n + 1) Λ') hin) 𝒞)
      (𝒱 : LAPots 𝔫 hG R₀ P₀ ν κ mm H.cubeTest.a₀v H.cubeTest.a₁v B₃ εBF cloc C.k n C.eM ρ α₀ α₁ E₀),
      𝔫.F.cGam ≤ c₀ → 𝔫.γ ≤ γ₀ → 𝔫.rM = avgHoloRadius rG C.L → ∀ {Br : ℝ} (hBr : 1 ≤ Br), Br ≤ Q.Br → ∀ {a₀ a₁ : ℝ}, X.SpaceRadii Br a₀ a₁ → mm / 2 ≤ a₀ →
      (∀ z : Site C.size, C.toScales.emb z ∈ gset S.seqDom (n + 1) Λ' ↔ z ∈ (C.r (n + 1) hk).unionSites Λ) →
      -- the coordinate setting of the bonds
      ∀ {τ : CoordSetting G (r0 (hS S.seqDom) (avgHoloRadius rG S.seqDom.L)) (hS S.seqDom) S.seqDom.mT S.seqDom.k n}, τ.Vref = X.avg →
      (∀ c, c ∈ τ.cset ↔ c ∈ cO S.seqDom n) →
      IsCoordinateLink ((ℓ.stepSeq S.hLR σ.region).cellNum_eq_nn hk) ((ℓ.stepSeq S.hLR σ.region).nn_toSeqDom_eq_L_mul_cellNum hk) τ
        (ℓ.stepCoordinateSets S.hLR σ.region) S.stepReference.toConfig →
      Λ ⊆ Cubes.shrink 1 (σ.region : Finset _) → Λ ⊆ C.cascadeStart hk σ.region σ.R →
      ∀ {X' : Finset (C.pi (n + 1) hk).Idx}, IsConn X' → (C.pi (n + 1) hk).unionSites X' ⊆ (C.r (n + 1) hk).unionSites (Cubes.shrink 1 Λ) →
      -- the potentials of the polymers
      ∀ {rM : ℝ} {F : ActNums} {hj : n + 1 ≤ S.seqDom.k} {mw : ℕ} {hmw : mw ≤ (oldSeq S.seqDom n).mM} {hC : RetainedBaseCells (oldSeq S.seqDom n) mw} {γ CD : ℝ}
        {ΩD : Set (Tor (ellT S.seqDom.L S.seqDom.mT))} [Fact (S.seqDom.IsWide ΩD)] (A : ActStep S.P.hG rM F hj hmw hC ΩD γ CD)
        (Ea : Finset (C.pi (n + 1) hk).Idx → ℂ) {Λ₀ : Finset (scaleGrid S.seqDom (n + 1)).Idx} (b V : Finset (scaleGrid S.seqDom n).Idx → ℂ)
        {T vR vW : Finset A.cubes.Idx → ℂ} (Aout : σ.outerBonds Λ → LieSpace S.P.hG),
      (∀ Y, IsConn Y → activityCentre A.cubes (stepGrid S.seqDom hj) Y = X' →
        (∀ (Aout : σ.outerBonds Λ → LieSpace S.P.hG) (c : LBond (walkSeq S.seqDom n mw hmw hC)), cm c ∈ cubeSet A.cubes Y →
          A.dataOf S.size_eq (σ.outerBonds Λ) Aout c = 0) → T Y = 0 ∧ vR Y = 0 ∧ vW Y = 0) →
      S.stepPolymer Λ A Ea (fun W => X.detPolymer hBr W) Λ₀ Λ' b V T vR vW Aout X' =
        ∑ᶠ (z : Tor (ellT S.seqDom.L S.seqDom.mT)) (_ : z ∈ S.seqDom.TL (n + 1) ∩ gset S.seqDom (n + 1) X'),
          X.newE 𝒱 Br hBr (gset S.seqDom (n + 1) X') (((hst.toStepGeometry hL Q hQ OD hNt).onRegion (gset S.seqDom (n + 1) Λ') hin).bg (gset S.seqDom (n + 1) X')) z +
          (Ea X' - X.E 𝒱 X') := by
  obtain ⟨c₀, hc₀, γ₀, hγ₀, H₁⟩ := exists_sum_newE_bg hG G.isConnected_carrier hrG R₀ hR₀
  refine ⟨c₀, hc₀, γ₀, hγ₀, ?_⟩
  intro C H n hk eM₁ R₂ ℓ σ S Λ hr P₀ ν κ mm B₃ εBF cloc ε₁ ΩDs hst hL Q hQ OD hNt ρ α₀ α₁ E₀ 𝔫 Λ' hin 𝒞 X 𝒱 hc hγ hrr Br hBr hQB a₀ a₁ hR hmm hset
    τ hτ hcs hlink hΛ hΛR X' hX'c hX' rM F hj mw hmw hC γ CD ΩD _ A Ea Λ₀ b V T vR vW Aout hv
  subst hr
  have hX'Λ : (C.pi (n + 1) hk).unionSites X' ⊆ (C.r (n + 1) hk).unionSites Λ := fun x hx =>
    mem_unionSites_of_mem_shrink (hX' hx) (by rw [dinf_self]; exact Nat.zero_le _)
  have h1 := H₁ X 𝒱 hc hγ hrr hBr hQB hR hmm (W := X') hX'c (gset_subset_of_unionSites_subset hj hset hX'Λ)
    ((ℓ.stepSeq S.hLR σ.region).cellNum_eq_nn hk) ((ℓ.stepSeq S.hLR σ.region).nn_toSeqDom_eq_L_mul_cellNum hk) (g := C.levelGrid n hk) rfl rfl (W' := X')
    (fun c c' h => iff_of_eq (congrArg (fun q : (C.pi (n + 1) hk).Idx => q ∈ X') (show (c : (C.pi (n + 1) hk).Idx) = c' from funext fun ν => ZMod.val_injective _ (h ν))))
    (T := ℓ.stepCoordinateSets S.hLR σ.region) (V := S.stepReference.toConfig) (fun c h => (hlink.mem_cset c).1 ((hcs c).2 (Or.inl h)))
    fun c h t w hw hw' => (congrFun (congrFun (congrArg (fun V => V.cast ((ℓ.stepSeq S.hLR σ.region).nn_toSeqDom_eq_L_mul_cellNum hk)) hτ) t) w).symm.trans (hlink.Vref c h t w hw hw')
  rw [stepPolymer_eq_of_subset A hΛ hΛR hset hX' Ea _ b V Aout hv]
  exact (show Ea X' + X.detPolymer hBr X' + (S.jacobianFactorPolymer X' : ℂ) =
    X.E 𝒱 X' + X.detPolymer hBr X' + (S.jacobianFactorPolymer X' : ℂ) + (Ea X' - X.E 𝒱 X') by ring).trans (congrArg (· + (Ea X' - X.E 𝒱 X')) h1)

end HistoryTests.BoundaryChangeStep

end WilsonLoop

end CoreLean

end
