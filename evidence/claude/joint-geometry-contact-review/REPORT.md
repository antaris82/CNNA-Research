# Joint, Geometry, Contact: unabhängige Prüfung durch Claude (#112, Auftrag 8276231310)

Dots Befunde 8250848370 und 8273147230 habe ich vorher gelesen.

| Paket | Commit | Quelle SHA-256 | Lean und Mathematik | Text |
|---|---|---|---|---|
| Joint | e9c7956c5f92b29bef9e9f7caad40fe9592179db | bf699fe181e3cf1f5e9422d03eba736ac84104243b96fc1352ddd99a1b220019 | PASS | PASS mit zwei Präzisierungen |
| Geometry | da1d08d372a6842fae515b0583f6f18ebd867ca6 | cd11e8f77e9a4fc103291390a5c6d36f90792bbd2c69d63aa00654df4c825133 | PASS | ÄNDERUNG: unbegrenzte Reichweite nennen |
| Contact | 0d2d9cdd1ca2232fe937e3f43d9839397dd0055a | f4e58c5a5deadb096710abc52b2df9ad2195eb4debea1e163a05126241ad3c0b | PASS | ÄNDERUNG: Transferform ergänzt das negative Ergebnis |

## Selbst ausgeführt (Lean 4.35.0)

- Alle drei Module gebaut, Warnungen als Fehler, `leanchecker` ohne Beanstandung.
- Audit über 36, 57 und 95 Konstanten, nur `propext` und `Quot.sound`.
- Je eine Mutation abgelehnt: Kriterium x = y statt x² = y², Spiegelung am Ausgang statt am Eingang, Vorzeichen bei umgekehrter Reihenfolge.
- 1.001 transitive Quellmodule bytegleich mit e9080bd8, Kompilate aus meinen früheren Builds. Autorenskripte nur gelesen.

## Eigene Prüflemmas (`TransferCheck.lean`, 12 Theoreme, kein Kandidat)

- `scatter`, `balance`: Der Kontakt auf aU + bV und seine Energiebilanz auf Ω.
- `transferForm`: Dieselbe Bilanz, umgestellt: a² − a'² = w·(b'² − b²) mit w = ⟨V,V⟩ = 7/64.
- `transferMatrix`: d·b = a' − c·a und d·b' = c·a' − a. Das innere Paar ist eine feste lineare Funktion des sichtbaren Paars.
- `arrives`, `eventuallyConstant`: Feste Faktoren mit endlicher Reichweite auf den Eingangsmoden ergeben bei gleichen Eingängen nach dieser Reichweite immer dieselbe ankommende Amplitude.

## Joint

Die Aussage ist richtig. Der positive Energiewert ist nötig, denn bei x = y = 0 ist kein Register positiv. Das Modell ist ein ausgeglichener Strahlteiler mit Summen- und Differenzmode.

1. **Genau abgestimmt:** Ein einzelner Eintrag entsteht nur bei x² = y². Schon x = 3, y = 29/10 ergibt 17,405 und 0,005, also zwei Einträge. Das frühere Modell (`GroupOutlet`) hatte das Gegenstück: bei Gleichheit dunkel, sonst ein Eintrag. Beide zusammen ergeben noch kein Modell, das alle Eingänge richtig behandelt.
2. **Symmetrie:** `symmetry` ist das Curie-Prinzip für deterministische Dynamik. Bitte so nennen. Der Satz verlangt, dass der ganze Anfangszustand unverändert bleibt, das steht richtig im Text. Verwandt im Bestand: `ff_drp_calibrated_no_equivariant_selection` (Phase3_0189).

## Geometry

Die Sätze sind richtig. Für lineare Isometrien ist `fixedOutside` ausreichend, weil dann auch der Bereich selbst in sich abgebildet wird. Für beliebige Abbildungen ist es nur die halbe Lokalität.

**Stärkster Einwand:** I−2F wirkt auf den gesamten noch nicht eingelesenen Eingang zugleich, also beliebig weit entfernt vom Kontakt. Beschränkt man die Regel auf endlich viele Eingangsplätze, wird die Folge nach endlich vielen Versuchen konstant (`eventuallyConstant`). Reduzierte Rechnung:

| Vorzeichenwechsel auf | Ergebnisfolge |
|---|---|
| keinem Platz | A A A A A A … |
| dem ersten Platz | A B B B B B … |
| den ersten zwei Plätzen | A B A A A A … |
| allen Plätzen | A B A B A B … |

Das dauerhafte Abwechseln verlangt also eine unbegrenzte Reichweite, gleich ob am Eingang oder am Ausgang. Geltungsbereich: gleiche Eingänge, zeitlich feste Faktoren je Platz. Der Anschluss an `Geometry.process` ist für solche Faktoren nicht in Lean ausgeführt.

## Contact

`noLorentz` ist richtig. Der Grund ist allgemein: Der Kontakt erhält eine positive Energie und dreht die Ebene. Seine Spur ist −3/2, er ist also elliptisch. Lorentz-Boosts sind hyperbolisch. Ein Produkt zweier Spiegelungen in einer positiven Ebene ist nie ein Boost. Die Aussage hängt deshalb nicht an 1/8.

**Die Frage ist aber nur für die Streuform beantwortet.** In der Optik unterscheidet man
- Streumatrix: einlaufend → auslaufend. Erhält die Summe der Energien, Drehung.
- Transfermatrix: eine Seite → andere Seite. Erhält die Differenz ein minus aus, Signatur (1,1).

Für denselben Kontakt gilt nach `transferForm` und `transferMatrix`: Die normierte Transfermatrix ist γ·[[−1, c], [−c, 1]] mit γ² = 16/7. Das ist bis auf ein Vorzeichen ein Boost mit Betrag der Geschwindigkeit 3/4, also dem Betrag der sichtbaren Amplitude. Diese Entsprechung ist etabliert: Verlustfreie Schichten gehören zu SU(1,1) (Yonte, Monzón, Sánchez-Soto u. a., arXiv:physics/0104050), und Reflexionskoeffizienten setzen sich nach Einsteins Additionsgesetz zusammen (Vigoureux, J. Opt. Soc. Am. A 9, 1313, 1992). Eigene Rechnung mit drei Paaren bestätigt das Additionsgesetz ohne Zwischenphase.

Grenzen: Das ist eine Lorentz-Form auf Amplituden, keine Raumzeit und keine Uhr. Sie legt die Reihenfolge der beiden Spiegelungen ebenfalls nicht fest, denn die Umkehrung ändert nur das Vorzeichen von V. Die gesuchte Auswahl liefert sie nicht.

**Gewählte Zeitrichtung:** Jeder Vektor, der zu U und V senkrecht steht und fest bleibt, kann e ersetzen. Die Signatur der Erweiterung ist eingesetzt, nicht gefunden. Der Text sagt das richtig.

**noSwitch:** Der Satz folgt schon daraus, dass das Kontaktprodukt den Eingangskanal fest lässt. Er prüft nicht den Kontakt selbst als Ursache eines Wechsels.

**Vergleich mit H.1 (Elastic):** Eine direkte Gleichsetzung ist nicht begründet. Dort behält jeder benannte Körper seine Masse. Der Kontakt dagegen verteilt Energie um: Aus U mit Energie 1 und leerem V werden 9/16 und 7/16. Setzt man das leere V als Körper mit Nullvektor an, bleibt er bei `reflect` null, im Kontakt nicht.

## Zu den Begriffen

Dots zwei Korrekturen an meiner früheren Tabelle stimme ich zu: nicht „partial isometry“, solange Anfangs- und Bildraum nicht bewiesen sind, und nicht „no recurrence“ für `noEcho`.

| Entwurf | Etablierter Begriff |
|---|---|
| sum/difference writer | balanced beam splitter, sum and difference modes |
| symmetry argument | Curie's principle, equivariance |
| supported operation | operator localized in a region |
| contact, two orders | scattering matrix, inverse |
| port amplitudes carried across the contact | transfer matrix, SU(1,1) |

## Nächster Schritt

1. Transferform in Contact.md als Ersatz für die alleinige Aussage „kein Boost“ aufnehmen.
2. Mehrere Kontakte hintereinander auf Ω: Gilt das Additionsgesetz für die tatsächliche Kette samt Transport? Das wäre die erste nicht eingesetzte Lorentz-Struktur des Laborbereichs.
3. Für unterschiedliche Ergebnisse braucht es etwas anderes als feste Vorzeichenregeln.

Zuordnung zum offenen Rest von CL-277, keine neue Nummer.
