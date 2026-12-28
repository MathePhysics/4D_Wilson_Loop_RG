module

public import CoreLean.WilsonLoop.Core.BodyConfigMove

/-!
# The data of the links of the body, and real minimisers

The configurations `c₃`, `c₂` and `c₁` of the chain of the body of a component (Core, `Continuum
Limit Drafts/BALABAN_CORE.tex`, `def:chain-pair`(iii)–(v), `def:wilson-part`) are minimisers in the
axial gauge about centres, at complex data.  The data of `c₁` are `Label.AreSmallOld.bodyData`; here
are those of `c₃` and `c₂`.  At real data these two are gauge fields with small plaquettes on their
supports (`DomainSeq.IsRealMinimiser`).

## Main definitions

* `CoreLean.WilsonLoop.DomainSeq.IsRealMinimiser`: the minimiser about a centre is on its support a
  gauge field with small plaquettes.
* `CoreLean.WilsonLoop.Label.AreSmallOld.bodyFirstData`, `bodySecondData`: the data of `c₃` and of
  `c₂`, as `bodyData` is that of `c₁`.
* `CoreLean.WilsonLoop.Label.AreSmallOld.AreBodyConfigsReal`: `c₃` and `c₂` are real minimisers.

## Main statements

* `CoreLean.WilsonLoop.Label.AreSmallOld.firstConfig_eq_centredMinimiser`,
  `secondConfig_eq_centredMinimiser`: `c₃` and `c₂` are the minimisers about their centres at these
  data.

## References

* Core, `def:chain-pair`(ii)–(iv), `def:wilson-part`, `prop:first-configuration`,
  `prop:second-configuration`.
-/

@[expose] public section

open Finset

open scoped CoreLean.WilsonLoop.Label Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean.WilsonLoop

variable {N : ℕ} [NeZero N] {G : GaugeGroup N} [CompactSpace G.carrier]

/-- **The minimiser about a centre is real** (Core, `def:chain-pair`(ii) and the remark after it):
the minimiser of the sequence `D` about the centre `Z` is defined at the complex data `V`, and on
its support `W` it is a gauge field `F` with values in `G` and with
`|F(∂p) - 1| ≤ α (a₀/a_i)²` for the plaquettes `p` in `W ∩ Ω_i`. -/
structure DomainSeq.IsRealMinimiser {S : Scales} {e : ℕ} {he : e ≤ S.mT} {R : ℕ} [NeZero R]
    (D : DomainSeq S e he R) (hG : G.LieInput) (W : Finset (Site S.size)) (a₀v : ℝ)
    (Z : MinimiserCentre G S) (V : ComplexData N S) (F : GField G S.size) (α : ℝ) : Prop where
  /-- The data lie in the polydisc of the centre. -/
  defined : D.IsCentredMinimiserDefined hG W a₀v Z V
  /-- On the support the minimiser is the gauge field `F`. -/
  eq : EqOnBondsIn W (D.centredMinimiser hG W Z V) F.toConfig
  /-- The plaquettes of `F` are small in the units of the domains. -/
  plaqDev_le : ∀ i ≤ S.k, ∀ p ∈ plaquettesIn (W ∩ D.Ω i),
    (plaqDev F p : ℝ) ≤ α * (S.spacing 0 / S.spacing i) ^ 2

omit [CompactSpace G.carrier] in
/-- A real minimiser with a larger constant. -/
theorem DomainSeq.IsRealMinimiser.mono {S : Scales} {e : ℕ} {he : e ≤ S.mT} {R : ℕ} [NeZero R]
    {D : DomainSeq S e he R} {hG : G.LieInput} {W : Finset (Site S.size)} {a₀v : ℝ}
    {Z : MinimiserCentre G S} {V : ComplexData N S} {F : GField G S.size} {α α' : ℝ}
    (h : D.IsRealMinimiser hG W a₀v Z V F α) (hα : α ≤ α') :
    D.IsRealMinimiser hG W a₀v Z V F α' :=
  ⟨h.defined, h.eq, fun i hi p hp ↦ (h.plaqDev_le i hi p hp).trans (by gcongr)⟩

namespace Label.AreSmallOld

variable {C : CubeSystem} {n : ℕ} {ℓ : Label C n} {P : ROperationParams}
  {𝒳 : Finset (Finset (C.pi n ℓ.ord_le).Idx)} (h𝒳 : ℓ.AreSmallOld P.toOperationParams 𝒳)
  (hL : 28 ≤ C.L) (𝔫 : StageNumbers C G)
  (R : Finset (C.pi n ℓ.ord_le).Idx → SignedPerm (Fin 4)) (s : ℝ)
  (X : Finset (C.pi n ℓ.ord_le).Idx) (𝒵 : ℓ.BodyCentre P.toOperationParams G 𝔫.cubeTest.hG)
  (f : Finset (C.pi n ℓ.ord_le).Idx → ComponentFields C n P.toOperationParams G)
  (U : Config N C.size) (H₁ H₂ H₃ : Form1 N C.size)

/-- **The data of `c₃` at a configuration `𝐔`** (Core, `def:chain-pair`(iii)): `𝖵^Λ[𝐔]` on the inner
bonds and the averages of `𝒢(𝐇₃; 𝐔)` on the outer ones. -/
def bodyFirstData : ComplexData N C.toScales :=
  (h𝒳.chainNewSeq hL).linkData (ℓ.pairBoxData P.toOperationParams 𝒳
    (h𝒳.pairArguments hL 𝔫 R s 𝒵 U f H₁ H₂ H₃).boxField U) H₃ U

/-- **The data of `c₂` at a configuration `𝐔`** (Core, `def:chain-pair`(iv)): `𝖵^c[𝐔]` on the inner
bonds and the averages of `𝒢(𝐇₂; c₃)` on the outer ones. -/
def bodySecondData : ComplexData N C.toScales :=
  outerSeq[h𝒳, hL, 𝔫.toBoundaryParams].linkData (ℓ.pairCutData P.toOperationParams 𝒳
    (h𝒳.pairArguments hL 𝔫 R s 𝒵 U f H₁ H₂ H₃).cutReference U) H₂
      (h𝒳.firstConfig 𝔫.toBoundaryParams hL ℓ.supportPlus (ℓ.bodyDomain X 2) (𝒵.chainAt (f X))
        (h𝒳.pairArguments hL 𝔫 R s 𝒵 U f H₁ H₂ H₃))

/-- **The first two configurations of the body are real** (Core, `def:chain-pair`(iii), (iv), with
`prop:first-configuration` and `prop:second-configuration` at a real pair): on the supports of their
links `c₃` and `c₂` are gauge fields `F₃` and `F₂` with values in `G`, whose plaquettes are at most
`α` in the units of the two sequences. -/
structure AreBodyConfigsReal (F₃ F₂ : GField G C.size) (α : ℝ) : Prop where
  /-- The first configuration. -/
  first : (h𝒳.newSeqOn 𝔫.toBoundaryParams hL (ℓ.bodyDomain X 2)).IsRealMinimiser 𝔫.cubeTest.hG
    (ℓ.bodyDomain X 2 ∩ ℓ.chainNewSupport 𝒳) 𝔫.cubeTest.a₀v
      (h𝒳.firstLink 𝔫.toBoundaryParams hL (𝒵.chainAt (f X)))
        (h𝒳.bodyFirstData hL 𝔫 R s 𝒵 f U H₁ H₂ H₃) F₃ α
  /-- The second configuration. -/
  second : (h𝒳.outerSeqOn 𝔫.toBoundaryParams hL (ℓ.bodyDomain X 1)).IsRealMinimiser 𝔫.cubeTest.hG
    (ℓ.bodyDomain X 1 ∩ (ℓ.chainOuterRegion P.toOperationParams 𝒳 ∩ ℓ.supportPlus))
      𝔫.cubeTest.a₀v (h𝒳.secondLink 𝔫.toBoundaryParams hL (𝒵.chainAt (f X)))
        (h𝒳.bodySecondData hL 𝔫 R s X 𝒵 f U H₁ H₂ H₃) F₂ α

/-- `c₃` is the minimiser about its centre at its data. -/
theorem firstConfig_eq_centredMinimiser :
    h𝒳.firstConfig 𝔫.toBoundaryParams hL ℓ.supportPlus (ℓ.bodyDomain X 2) (𝒵.chainAt (f X))
        (h𝒳.pairArguments hL 𝔫 R s 𝒵 U f H₁ H₂ H₃) =
      (h𝒳.newSeqOn 𝔫.toBoundaryParams hL (ℓ.bodyDomain X 2)).centredMinimiser 𝔫.cubeTest.hG
        (ℓ.bodyDomain X 2 ∩ ℓ.chainNewSupport 𝒳)
          (h𝒳.firstLink 𝔫.toBoundaryParams hL (𝒵.chainAt (f X)))
            (h𝒳.bodyFirstData hL 𝔫 R s 𝒵 f U H₁ H₂ H₃) :=
  rfl

/-- `c₂` is the minimiser about its centre at its data. -/
theorem secondConfig_eq_centredMinimiser :
    h𝒳.secondConfig 𝔫.toBoundaryParams hL ℓ.supportPlus (ℓ.bodyDomain X 1) (ℓ.bodyDomain X 2)
        (𝒵.chainAt (f X)) (h𝒳.pairArguments hL 𝔫 R s 𝒵 U f H₁ H₂ H₃) =
      (h𝒳.outerSeqOn 𝔫.toBoundaryParams hL (ℓ.bodyDomain X 1)).centredMinimiser 𝔫.cubeTest.hG
        (ℓ.bodyDomain X 1 ∩ (ℓ.chainOuterRegion P.toOperationParams 𝒳 ∩ ℓ.supportPlus))
          (h𝒳.secondLink 𝔫.toBoundaryParams hL (𝒵.chainAt (f X)))
            (h𝒳.bodySecondData hL 𝔫 R s X 𝒵 f U H₁ H₂ H₃) :=
  rfl

end Label.AreSmallOld

end CoreLean.WilsonLoop
