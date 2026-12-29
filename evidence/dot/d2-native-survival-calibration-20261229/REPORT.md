# Native dimensionlose Überlebensuhr: Ordnung, Injektion und Fehlerkontrolle

Ziel: Zeitparameter von der tatsächlichen homogenen Outlet-Survival-Beobachtung unterscheiden und diese Beobachtung als relative Kalibrierung mathematisch rechtfertigen. Keine SI-Einheit, keine allgemeine Uhr aus beliebigen Zustandsablesungen, keine Übertragung des Ergebnisses auf andere Präparationen.

## Bestandskontrolle

Exact main 5ecf7c0e219732b7552676696307d5928e4ef2df, Tree 110e1418db1ef9256e534df789184dde375f6cdd. Native Produktionsquelle PHASE_III/Phase3_0270/NativeEuler.lean ist unverändert im lokalen Checkout d78726ea42cc091791aaee126b2063b10414bc37 und in der exakt gebundenen Abhängigkeitskette von 57f9ec2612a12f5de9d9fca1ac6a6c207039ba57. NativeEuler.exp_exists L273, exp_unique L279, exp_pos L420, exp_bound L465, scaled_survival L380. ExpNeg ist die tatsächlich konstruierte dyadische Euler-Grenzwertrelation, nicht Mathlib-Exp.

Historische, nicht zur produktiven Importkette gehörende Quelle knowledge/reports/PAPER_H/born_reduction/EulerLaw.lean auf 5ecf7c0e enthält bereits pow_product, euler_product, exp_add, exp_zero, scaled_zero, scaled_sum; der README verweist explizit auf diese Additionsregel. Diese Quelle wurde wiederverwendet mit ausschließlich zwei mechanischen Änderungen (import NativeEuler -> import Phase3_0270.NativeEuler und Entfernen des nicht benötigten maxHeartbeats-Optionssatzes). Keine Änderung der mathematischen Aussagen; frischer Build und Kernel PASS. In der produktiven Kette und in den sonstigen tatsächlich gefundenen ExpNeg-Vorkommen (BornClock, BornBoth, historische BornCriterion/BornTest) fand sich keine strikte Ordnungsreflexion oder Injektion des Exponenten.

Auch historische EulerCut.lean im selben Wissensbasis-Ordner enthält bereits einen rationalen Cut-Plan (before, bounds, cut_limit für τ : QStar), nicht produktiv. Das vorherige neue TimeSchedule erweitert auf eine beliebige einzelne benannte native Realdauer (TreeR QStar) und liefert selbst für τ=0 stets positive Schrittzahlen; keine globale Wahlfunktion.

## Neue Lean-Resultate in SurvivalCalibration.lean

Für x,y ≥ 0, ExpNeg x u, ExpNeg y v und x ≤ y entsteht die exakt geschlossene beidseitige Fehlerabschätzung

    v·(y−x) ≤ u−v ≤ y−x.

Beweis: ExpNeg des nichtnegativen Differenzexponenten d=y−x existiert und ist positiv. Das bereits vorhandene Additionsgesetz bindet v=u·w, wobei ExpNeg d w; NativeEuler.exp_bound gibt w·d≤1−w. Die neue exp_lower folgt direkt aus NativeEuler.estimate mit n=0, a=0, e=d: 1−w≤d. Multiplikation und u≤1 liefern die beiden Schranken. Alles konstruktiv und ohne vorausgesetzten Sinus/Exponential-/Logarithmussatz.

Daraus folgen exp_order_iff und exp_strict_iff:

    x≤y ↔ v≤u     und     x<y ↔ v<u.

Wegen der exakten oberen Schranke gilt die strikte Rückrichtung ohne Annahme einer Entscheidbarkeit von x≤y. exp_injective beweist die Gleichheitsreflexion, während NativeEuler.exp_unique schon die andere Funktionalitätsrichtung liefert.

actual_survival_exponent verbindet die Beobachtung mit dem tatsächlich nativ definierten Outlet:

    scaledTime b (n b) → τ
    cl104Pow (nativeOutletSurvival b) (n b) → u
    ⇒ 0≤τ, ExpNeg (16τ) u, 0<u≤1.

Die beiden Grenzwerte sind hier gegebene Konvergenznachweise. Aus dieser Verbindung erhalten wir survival_time_order für zwei beliebige Schrittpläne mit solchen Grenzwerten:

    τ≤σ ↔ v≤u
    τ<σ ↔ v<u.

survival_time_injective: gleiche Survival-Grenzbeobachtung u impliziert τ=σ. Kein Rückgriff auf eine angenommene reelle Exponentialfunktion. survival_lag_bounds liefert bei τ≤σ tatsächlich

    v · 16(σ−τ) ≤ u−v ≤ 16(σ−τ).

Für einen bekannten positiven unteren Survival-Wert v≥c>0 ist die inverse Kalibrierung dadurch quantitativ kontrolliert. Bei sehr kleinen Survival-Werten verschlechtert sich diese Kontrolle; sie ist nicht global gleichmäßig über den gesamten Bereich 0<u≤1.

Das beweist zunächst eine einwertige und strikt geordnete **Identifizierbarkeit** der gegebenen konvergenten homogenen Outlet-Dauer aus ihrer Survival-Beobachtung; es wird weder vorausgesetzt noch behauptet, dass ein beliebiges unkalibriertes Gedächtnis-/Charge-Readout denselben Exponenten trägt, dass alle beliebig beobachteten u tatsächlich erreichbar sind, oder dass schon eine beliebige nichtpositive bzw. modulfreie Survival-Folge in jeder Situation eine native Uhr bestimmt. Offene physikalische Einheiten und tatsächliche Synchronisierung der verschiedenen Uhrträger bleiben getrennt. Verhältnisse und Fehlerkontrolle gelten auf dem angegebenen homogenen Outlet-Modell; siehe bestehende Gegenbeispiele Res17Time.no_scalar_clock und MemoryDuration.scale_ambiguity.

## Prüfnachweis

Lean 4.35.0, zwei frische direkte Builds mit -j1 -DwarningAsError=true Exit0, zwei leanchecker-Replays Exit0, 18/18 öffentliche #check/#print axioms PASS (2 Quot.sound, 16 propext+Quot.sound). Keine klassische Auswahl, keine neuen Axiome. Wiederverwendete NativeEuler-Importabhängigkeiten stammen aus exakt verifiziertem 57f9ec26-Stock, kein neuer Default-Lake-Produktionsbuild. Keine produktiven Refs verändert. Eigenständige unabhängige Prüfung der neuen Aussagen und der wiedergebundenen historischen Draft-Quelle steht noch aus.

## Erweiterung: tatsächliche Beobachtung als Kriterium der variational ausgezeichneten Dauer

SurvivalOptimal.lean verknüpft dieses Paket mit dem zuvor erstellten TimeSelection-Paket. matching_survival_iff_duration zeigt für gegebenen konvergenten tatsächlichen homogenen Outlet-Plan mit T_b→τ, Survival→u und θ≥0:

    ExpNeg(θ+θ,u) ↔ oct·τ=θ.

matching_survival_iff_minimum liefert unter den früheren Bedingungen τ>0, hτ=1 genau

    ExpNeg(θ+θ,u) ↔ price(τ,h,θ)=θ.

Der tatsächlich beobachtete Survival-Grenzwert trifft das vorhergesagte Optimum damit genau dann, wenn τ=θ/8; nicht nur eine einseitige notwendige Bedingung. Eine tatsächliche autonome Dynamik, die diesen Grenzwert auswählt, bleibt offen. Keine empirische Behauptung über beliebige Apparate.

Erweiterung: SurvivalOptimal kompiliert frisch; leanchecker und beide öffentlichen Profile PASS (beide propext+Quot.sound). Gesamt nun 3/3 Builds, 3/3 Kernel, 20/20 Profile (2 nur Quot.sound, 18 beide). Zusätzlich TimeSelection aus dem vorigen viermoduligen exakten Prüfpaket gebunden.
