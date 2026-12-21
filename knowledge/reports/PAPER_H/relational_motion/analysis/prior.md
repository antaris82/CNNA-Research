# Welche Lorentz-Aussage bereits vorliegt

Gelesener Projektstand [6e926761](https://github.com/antaris82/CNNA-Research/tree/6e9267614d8673556c64823b155b793314ef9fb5) vom 21. Dezember 2026. Die Angaben beruhen auf dem Quelltext und den Tabellen `proof_obligations` und `_review_changes` der rekonstruierten Forschungsdatenbank. Die folgenden Verweise verwenden Pfade ab der Projektwurzel. Sie dokumentieren Vorarbeiten ohne eigenen vollständigen Kernel-Replay dieser Quellen.

## Vom Takt zur Intervallmessung

Der nächstliegende native Anschluss steht in `PHASE_III/Phase3_0247/CR56640a52MemoryDuration.lean`. Auf der dort betrachteten binären Paketbahn mit nichtverschwindendem Signal identifiziert `date_iff` den zum Alter passenden Zeitstempel bei **vorgegebener** Dauer $h$ und **vorgegebenem** Boost. Für $h>0$ rekonstruiert `reaches_iff` die Taktordnung. Nach `tick_interval` ist das Intervall aufeinanderfolgender transformierter Stempel $h^2$. Dagegen stimmen bei $h=1$ und $h=2$ sämtliche Ordnungsvergleiche überein, obwohl sich die Intervalle unterscheiden. Genau dies zeigt `scale_ambiguity`. Die in `additive_duration_zero` verwendete Ablesung aus den drei paarweisen Gram-Daten kann auf dieser Bahn bei geforderter Additivität nur Dauer null liefern.

Die Definition `ResponseCone.Boost` in `PHASE_III/Phase3_0246/CR66c3a130ConeTime.lean` verlangt zwei positive Faktoren $u,v$ mit $uv=1$. Die Sätze `boost_interval`, `coord_interval` und `frame_interval` verknüpfen die Nullkoordinaten, die Differenz der Koordinatenquadrate und bei geeignetem selbstadjungierten Operator die vorzeichenbehaftete Paarung eines markierten Rahmens. Für den ebenen Takt folgen durch Einsetzen

$$
\Delta T=(u+v)h/2,\qquad \Delta X=(u-v)h/2,\qquad
(\Delta T)^2-(\Delta X)^2=h^2 .
$$

Dies ist eine unmittelbare algebraische Folgerung. Eine unabhängige Herleitung von Zeitdilatation müsste zeigen, weshalb gerade diese Faktoren auftreten, weshalb die lokale Uhr $h$ anzeigt und wie eine räumliche Ablesung dieselbe Verschiebung $\Delta X$ liefert. Die Ordnung allein bestimmt die beiden Faktoren und ihre Normierung nicht. Im selben Modul zeigt `no_common_clock_minimum` an zwei speziellen Ereignissen, dass zwei Ablesesysteme keinen gemeinsamen frühesten Treffpunkt nach beiden Zeitkoordinaten haben müssen.

## Was bereits bewegt wird

- `PHASE_II/RESEARCH_R237_GENESIS_DYNAMICS/R237_SplitMotion.lean` zeigt in `r237_boost_plane` die Wirkung $(x,y)\mapsto(ax+by,bx+ay)$ auf einer benannten Ebene. `r237_boost_preserves_twisted` verwendet $a^2-b^2=1$ als Voraussetzung.
- `PHASE_III/Phase3_0251/CR270e0dabMobileFrame.lean` beweist mit `moving_covariance` die Beziehung $T B_j(L)=B_{j+1}(L)T$ zwischen einem Schritt und den mitwandernden Lorentzoperationen. `CR270e0dabPacketScreen.lean` liefert `wave_covariance`. Die Bedingung, dieselbe Operation auf sämtlichen überlappenden Rahmen durch eine einzige globale Abbildung zu realisieren, scheitert im ersten Modul für den untersuchten Boost mit nichtverschwindendem Mischkoeffizienten an `overlap_test` und `no_global_boost`. Der Übergang zwischen zwei lokalen Rahmen hat damit eine eigene Verträglichkeitsbedingung.
- `PHASE_III/Phase3_0244/CL205HArmBoost.lean` zeigt in `h_arm_boost_not_invariant` eine nichtverschwindende Wirkung der binären Uhr auf den untersuchten Boost. In `PHASE_III/Phase3_0246/CR66c3a130GeometryBridge.lean` erzwingen die zwei dort geforderten Vertauschungsrelationen mit dem markierten selbstadjungierten Boost für zwei bezüglich der positiven Energie schiefsymmetrische Translationsgeneratoren deren Verschwinden (`marked_boost_translation_obstruction`). Dieser Ausschluss gilt für genau diese Darstellung.
- `PHASE_III/Phase3_0163/GenesisMassBoostCriterion.lean` zeigt in `ff_mass_boost_product_invariant` die Verträglichkeit der verketteten Operatoren mit einem Boost bei vorausgesetzter reziproker Skalierung. Bei verschiedenen Skalierungen, surjektivem homogenem Boost und proportionalen Teiloperatoren verschwindet das Produkt unter den dortigen Hypothesen (`ff_mass_boost_proportional_product_zero`). Das Kriterium liefert noch keinen Trägheitsparameter.

Die klassische Vergleichsschicht in `CONTINUUM_RESEARCH/MATHLIB_BRIDGE/Kinematics/SplitComplexLorentz.lean` enthält `boost_sectors`, `gamma_eq_cosh` und `velocity_eq_tanh`. Hier ist die Boostwirkung über die Rapidität definiert. `Task20ShellGeodesic.lean` beweist `rapidityPoint_is_geodesic` für die Kurve auf der Einheitsschale. Eine Geodäte auf der Schale allein identifiziert keine Bahn einer lokalisierten Anregung im Raum.

## Anschluss an die Paper und vorhandenen Pflichten

`knowledge/reports/PAPER_INTERFACES.md` ordnet A die Geometrie, B den Geltungsbereich von Grenzschlüssen, C die algebraischen Wirkungen, D1 die Moden, D2 die Bewegung, E die Einträge, F den Zeitvergleich und G die physikalischen Strukturtests zu. Der Schwerpunkt dieser Frage gehört nach H. `knowledge/reports/PAPER_H/LIMITS.md` formuliert bereits beobachterabhängige Translationsuntergruppen und trennt die Spektralenergie von der Energie einer klassischen Bahn. `CLOCKS.md` und `SPECTRUM.md` im selben Verzeichnis behandeln die Kalibrierung und die Abhängigkeit von der Zuordnung zu Schalen.

Am gelesenen Stand ist CL-205 als Kandidat angenommen. CL-207 ist offen, CL-209 und CL-213 sind Teilstände. Für lokale Dauer, Taktskala und Synchronisation besteht bereits `CR-chatgpt-03dc414becd34a14a4168b9a4c443c15`, für globale Verträglichkeit bewegter Rahmen `CR-chatgpt-d885a546ed604ed0be1469024fc4caec`. Über diese Fragen hinaus geht der gemeinsame Test an **derselben** bewegten Präparation mit unabhängig abgelesenem Ortsversatz, Uhrenvergleich und gerichteter Zusatzenergie. Die Variation einer Zeiteinheit bei festem Zustand allein erfüllt diesen Test nicht.
