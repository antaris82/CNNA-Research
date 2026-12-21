# Was ein autonomer Stoß auf Ω leisten kann

**Paper H · 21. Dezember 2026 · CL-295 bis CL-299 · unversiegelte Forschungsentwürfe**

Ein ruhender Empfänger, ein anlaufender Geber, ein Schrittgesetz für die ganze Entwicklung. Wir prüfen, ob sich nach der Begegnung die Bewegung des Empfängers, der Rückstoß, ein entsprechender Energieverlust des Gebers und ein anderer Uhrengang gemeinsam erklären lassen. Ausgangspunkt sind die [relationalen Zeiten und endlichen Ω-Wörter](../relational_motion/README.md). Die neue Untersuchung enthält drei verschiedene Kopplungen und ergänzende Uhrenkontrollen. Ihre Resultate dürfen nur innerhalb der jeweiligen Konstruktion zusammengeführt werden.

| Konstruktion | Nachgewiesen | Entscheidende Einschränkung |
|---|---|---|
| [Zeitlich überlappende Eingänge](analysis/contact.md) | Reversibler Kontakt auf Ω, freie Vorgeschichte, gerichtete Energieabgabe und Weiterlauf | Die markierten Ausgangsanteile laufen auseinander |
| [Elastische Amplituden](analysis/elastic.md) und [Ω-Realisierung](analysis/lift.md) | Verlust des Gebers, Zielstrom und kleinerer normierter Takt am selben Viererfenster | Zusatzannahmen zu Elastizität und Nichtdurchdringung. Die harte Regel ist nicht überall stetig fortsetzbar |
| [Zwei gekoppelte Gittergänge](analysis/bands.md) mit [mitlaufenden Vergleichspfaden](analysis/ports.md) | Anlauf, Reflexion, beschleunigtes Ziel, zwei geänderte Phasenanzeigen und exakt umgekehrte relative Geschwindigkeit einzelner Moden | Produktgitter und Randregel gewählt. Ein spektrales Impulsgesetz scheitert bei verschiedenen Breiten |
| [Mitlaufender Kontaktpartner](analysis/clock.md) | Ein Uhrensignal kann sich bei unveränderter asymptotischer Geschwindigkeit ändern | Der Partner hat keinen dynamischen Rückstoß |

## 1. Was eine Änderung der relativen Zeiten bewirkt

[Contact.lean](src/Contact.lean) realisiert eine zustandsabhängige Drehung auf dem benannten Ω-Träger. Eine Verschiebung der Startzeiten entscheidet, welche Eingänge gleichzeitig am gewählten Kontaktort anliegen. Ohne zeitliche Überlappung bleibt die gesamte freie Entwicklung unverändert. Bei Überlappung bestimmen die beiden einlaufenden Kontrollamplituden die Drehung. Der Zeitpunkt ist kein Eingabeargument der Kopplung. `stream_scattering` berechnet für hinreichende Fenster alle betrachteten gestreuten Ausgangswerte aus den zugehörigen Eingangsablesungen, auch für beliebige Anfangsdaten. Die Energie der Steuerkanäle begrenzt die erreichbare Wirkung.

Bei den in der Kontaktstudie angegebenen Eingängen ändern sich die Paare aus Energie und Richtungsstrom beim Kontakt.

$$
A:(2,2)\longrightarrow(5,-3),\qquad B:(5,-5)\longrightarrow(2,0).
$$

Die Gesamtwerte bleiben $7$ und $-3$. Der erste Marker übernimmt drei Energieeinheiten und kehrt seine Schwerpunktsrichtung um. Sein $E^2-J^2$ wächst von null auf 16. Derselbe Wert ist hier der Koeffizient einer quadratisch wachsenden Breite vor Normierung. Das ist eine Warnung vor der Gleichsetzung dieser Größe mit einer Bindungsenergie oder einer stabilen Ruhemasse.

Bei [Kontakt am kleinsten Abstand](analysis/delay.md) kann die Begegnung im untersuchten Eingangsband dagegen mitwandern. Ein geänderter Zeitversatz des Gebers verschiebt den Schwerpunkt der umgelenkten Intensität. In 18 endlichen Läufen blieb der Unterschied der sechs späten Mittelwerte bei Änderung allein des Versatzes kleiner als $10^{-7}$. Für die Breiten 8 und 16 mit positivem Randvorzeichen bewirken 192 Schritte Verzögerung rund 197,595 Schritte Verschiebung. Die Gewichte am Kontakt erklären die Abweichung vom einfachen Mitverschieben.

## 2. Wann der Energieverlust tatsächlich die kinetische Form besitzt

[Elastic.lean](src/Elastic.lean) untersucht eine andere Begegnung. Beide Richtungsgewichte werden insgesamt erhalten. Zusätzlich fordern wir, dass für jeden Teilnehmer das Produkt seiner beiden Richtungsgewichte gleich bleibt. Dies ist die elastische Hypothese. Bei anfänglicher Annäherung schließt die Forderung ausbleibender Durchdringung den freien Durchgang aus. Damit ist der andere Ausgang erzwungen. Aus den vier Amplituden lässt sich die dazu passende Spiegelung konstruktiv bilden.

[OmegaLift.lean](src/OmegaLift.lean) realisiert diese Abbildung auf dem positiven Bereich des Ω-Energieträgers. `measured_clock` verwendet ein ruhendes, positiv besetztes Ziel mit gleichen Richtungsamplituden und einem Überschuss des Gebers in der positiven Richtung. Seien $E_0$ die anfängliche Zielenergie, $K$ der gemessene Energieverlust des Gebers, $v'$ der normierte Zielstrom und $T'$ die normierte Differenz zweier Interferenzportenergien des Ziels. Dann gilt

$$
v'>0,\quad 0<T'<1,\quad v'^2+T'^2=1,\quad KT'=E_0(1-T').
$$

Also $K=E_0((1-v'^2)^{-1/2}-1)$. Der Faktor stammt in dieser Konstruktion aus einer separaten Ablesung an den Zielamplituden. Bei kleinen Strömen ist $K=E_0v'^2/2+O(v'^4)$. Das Produkt der beiden Zielamplituden bleibt fest, während die Normierung sich ändert. Eine fortlaufend tickende Uhr und eine freie Bahn mit dieser geometrischen Geschwindigkeit folgen aus der einmaligen Ablesung allein nicht.

**Schranke der Vervollständigung.** Für die gesamte Klasse der in `hard` präzisierten Gesetze widersprechen sich Stetigkeit am einseitigen Rand und universelle harte elastische Streuung. Zwei Folgen zeitartig einlaufender Zustände konvergieren zum selben Ω-Zustand, während die ausgelesenen Energien bei $3/4$ und $7/8$ bleiben. Dies trifft jede Realisierung mit diesen Voraussetzungen. Es widerlegt keine elastische Streuung auf einem beschränkten Sektor. Dort ist eine quantitative Fehlerschranke möglich. Für die konstruierte Abbildung kontrolliert das Verhältnis der gesamten Richtungsenergien die Verstärkung von Anfangsfehlern.

## 3. Wie weit eine einheitliche freie und wechselwirkende Dynamik trägt

In der [Gitterstudie](analysis/bands.md) sind die beiden freien Schritte aus den bereits geprüften nativen Koeffizienten aufgebaut. Die zusätzliche Produktstruktur und die reflektierende Randpermutation liefern ein autonomes unitäres Vergleichsmodell. Die Randregel ändert nur den einwärts laufenden Kanal an der minimalen Trennung. Sie gibt keine Wellenzahl, Gangrate oder Stoßzeit vor. Die Fourierlösung bestimmt den einzigen anderen positiven Streuzweig für echten Anlauf.

Bei den Breiten 16 und 8 trifft eine bewegte Anregung auf eine im Schwerpunkt nahezu ruhende zweite. Zwei Paare schwach gestörter Vergleichsleitungen je Teilnehmer laufen vom Anfang bis zum Ende ohne Umschaltung. Die Geschwindigkeiten werden unabhängig über die gerichteten Schübe abgelesen. Im numerischen Test einer festen Gesamtwellenzahl ergaben sich bei 1 536 Schritten

| Fenster | Strom des Gebers | Strom des Ziels | Anzeige des Gebers | Anzeige des Ziels |
|---|---:|---:|---:|---:|
| Einlauf | 0,888778 | 0,000002 | 0,458201 | 0,999619 |
| Auslauf | −0,414919 | 0,750606 | 0,909265 | 0,660684 |

Die [Fehlerrechnung](analysis/ports.md) trennt Bandbreite, endliche Vergleichsstärke und unvollständige Trennung. Bei gemeinsamer Auswertung über Einlauf, Stoß und Auslauf gehen Richtungswechsel der beiden Phasenquadraturen in die Anzeige ein. Ihre Beträge sind im Allgemeinen nicht additiv. Bei einem schmalen freien Paket liefern sie einen Gangvergleich, dessen Übertragung auf die Eigenzeit einer Uhr mit Gedächtnis eine weitere Beweispflicht ist.

**Erhalten bleiben die Summen der Phasen modulo $2\pi$.** Auf dem gewählten positiven Zweig ist die Frequenzsumme eindeutig. Die Zunahme von $\omega_2$ gleicht den Rückgang von $\omega_1$ aus. Die Größen $E_i=\sin\omega_i$ und $p_i=a_i\sin k_i$ sind davon verschieden. [BandLock.lean](src/BandLock.lean) beweist eine [Sperre](analysis/lock.md). Schon zusätzliche Erhaltung der Summe der spektralen Impulse erzwingt bei ungleichen festen nativen Breiten unveränderte positive Einzelmoden. Bei gleicher Breite bleibt als nachweisbare Änderung die Vertauschung. Dies schränkt eine bestimmte Interpretation des diskreten Modells ein. Es verbietet keine allgemeinere Streuung mit weiteren Kanälen.

[CollisionPhase.lean](src/CollisionPhase.lean) und [PairPorts.lean](src/PairPorts.lean) zeigen, weshalb trotzdem eine relativistische Relation erhalten bleibt. Die beiden Phasenprodukte bestimmen $G=E_1E_2-p_1p_2$. Auf dem reflektierten Zweig kehrt sich $(p_1E_2-E_1p_2)/G$ exakt um und $m_1m_2/G$ bleibt gleich. Die beiden Größen lassen sich über gegenläufige Portpaare auf demselben Gittersektor bestimmen. Der [exakte Unterschied zum additiv elastischen Stoß](analysis/ports.md) verschwindet in der untersuchten gleichzeitigen Verfeinerung von Skala und Anregung. Eine universelle Lorentzsymmetrie aller Zustände wurde nicht nachgewiesen.

### Eine additive Anzeige und ihre Grenze

Der [positive Vergleich der freien Drehrichtung](analysis/additive.md) vermeidet den Verlust durch die nachträgliche Betragsbildung. Die richtungswechselnde Komponente der freien zeitlichen Differenz wird mit deren Vorzeichenoperator verglichen. Seine endliche Näherung benötigt weder den Stoßzeitpunkt noch einen eingegebenen Geschwindigkeitswert. Der Grenzgang freier Moden ist $m/E$. Ein zusätzlicher Vergleichskanal pro Vorzeichen und Teilnehmer liefert die Summe der positiven Anzeigen im Grenzwert schwacher Kopplung. Bei den vier Viertelfenstern des oben beschriebenen Versuchs ergibt das für das Ziel 0,999697, 0,980522, 0,675955 und 0,660713. Die Anzeige über den ganzen Lauf beträgt 0,829222 je Schritt. Die direkte Summe der Erwartungen am ungestörten Paket ergibt 0,829223 je Schritt. [ClockAxis.lean](src/ClockAxis.lean) prüft den reellen algebraischen Kern und die Addition endlicher Listen. Die Referenz aus der freien Entwicklung und ihre räumliche Reichweite bleiben Modellentscheidungen.

Die [Bilanz im selben Band](analysis/work.md) verknüpft den Verlust des Gebers an Phase bei einem anfangs ruhenden Ziel mit dessen späterem Gang. Auf dem unteren Abschnitt beträgt er $K_\omega=\arcsin(m/T)-\arcsin m$. Die Ableitung nach der Geschwindigkeit zeigt ein positives Trägheitsmaß mit Ruhewert $m/a$. Die Gegenprobe ist scharf. Bei $k$ und $\pi-k$ sind Strom und positiver Gang gleich, die Frequenzen und die Vorzeichen der Krümmung im Allgemeinen verschieden. Eine eindeutige Rekonstruktion aus diesen beiden Ablesungen allein scheitert.

### Welche Wirkung des Außenraums wäre mindestens notwendig?

Die [Bilanzkontrolle](analysis/balance.md) prüft, ob die spektrale Abweichung durch übersehene Kanäle getragen werden könnte. Bei festgehaltenen Ein- und Ausgangsmoden ist die Änderung der Summen entweder null oder betragsmäßig im Impuls größer als in der Energie. Unter der zusätzlichen Schranke $E\ge |p|$ für die Ergänzung reichen dann weder reine Abstrahlung noch reine Aufnahme. Für die zentrale Mode mit Breiten 16 und 8 wären bei additiver Bilanz mindestens 0,016895 eingehende und 0,044769 ausgehende Energieeinheiten nötig, auf sechs Stellen gerundet. Die untere Schranke ist eine Anforderung an eine mögliche Umgebung. Ein realisierter Transport aus dem Ω-Rest bleibt offen.

## 4. Gegenkontrolle und nächste Beweispflichten

Die [rückwärts geprüfte Uhrenkontrolle](analysis/clock.md) illustriert einen wichtigen Fehlschluss. Eine frei gewählte Vergleichspräparation kann eine andere Geschwindigkeit haben als die wirkliche freie Vergangenheit desselben Prozesses. Bei einem nach links laufenden Partner mit einem Platz pro Takt stimmen die asymptotischen Geschwindigkeiten im Ein- und Auslauf exakt überein. Dennoch sinkt die untersuchte Gangrate um mehr als $0{,}045$. Daher lässt sich eine beobachtete Taktänderung allein nicht eindeutig als kinematische Zeitdilatation deuten.

| Aufgabe | Paper | Offener Kern |
|---|---|---|
| CL-295 | D2 mit A, E, H | Verteilten Kontakt aus Ω rechtfertigen, Rückwirkung und Bindung der Marker kontrollieren |
| CL-296 | H mit A, D2, E, F | Elastische Auswahl und Definitionsbereich herleiten, singulären Rand kontrollieren |
| CL-297 | D2 mit B, D1, F, H | Zwei-Anregungs-Raum und Kontaktgesetz nativ auf Ω konstruieren, Streulimes prüfen |
| CL-298 | H mit B, D1, D2, G | Additive Arbeit und Rückstoß gegen die Spektralsperre testen, mögliche weitere Kanäle bilanzieren |
| CL-299 | F mit B, D2, E, H | Gemeinsam transportierte, additiv ablesbare Uhr aus der Dynamik gewinnen |

Die Zuordnung ergänzt CL-289 bis CL-294. Eine Schließung oder unabhängige Annahme wird nicht beansprucht.

## 5. Prüfstand und fachliche Abgrenzung

Die acht [Lean-Entwürfe](src/) bauen auf der [Vorgängerstudie](../relational_motion/src/) auf. **Die Rechnungen über die adressierten Ω-Anregungen sind Vergleichsrechnungen.** Die Energievektoren und ihre reellen Koordinaten gehören zum benannten Träger. `Contact` und `OmegaLift` verwenden über `OmegaCell` externe Adressen und Fenster mit `Int` und `Nat`. `ClockAxis` verwendet für die endlichen Fenster `List`. Die offenen nativen Ziele verlangen zusätzlich eine Herleitung mit der NumberFoundation. Ein Replay allein beseitigt diese Abhängigkeiten nicht.

Für CL-277 und CL-291 gibt es jetzt zusätzlich [native Fassungen der Grundmodule](../relational_motion/native_port/README.md) mit Pfadkoordinaten. Dieser Fortschritt betrifft `FirstEventTreeN` und `OmegaCellTreeN`. Die vorliegende Kontaktstudie importiert weiterhin die adressierte Vergleichsrechnung `OmegaCell`. Die Übertragung der Kontaktsteuerung und der elastischen Abbildung auf `OmegaCellTreeN` ist Teil von CL-295 und CL-296. Eine Änderung am Beweisstatus wird dadurch nicht beansprucht.

Der [erste Lauf](replay.txt) nutzte den Ausgangsstand [235c9a07](https://github.com/antaris82/CNNA-Research/tree/235c9a075c4602eaad3b126342eb8f07ffc0bbc3) mit 23 älteren und sieben neuen Entwurfsmodulen. Der [Ergänzungslauf](cone_replay.txt) auf der Zwischenfassung 93459928 fügt zwölf Sätze der Bilanzkontrolle hinzu. Der [gemeinsame Replay](combined.txt) prüft die acht neuen Quellen und alle 27 Vorarbeiten einschließlich der vier neuen Module mit nativen Pfaden gegen den [Stand 79bcf004](https://github.com/antaris82/CNNA-Research/tree/79bcf004728e04c07b62b25e55210054ff67da0d). Der Lauf mit Lean 4.35.0 verwendet Warnungen als Fehler, zwölf ausgewählte Lake-Ziele, leanchecker und Axiomabfragen für 35 Studienmodule mit 770 öffentlichen Theoremdeklarationen. 283 davon stammen aus den acht neuen Dateien. Ihre Abfragen nennen 51-mal nur `Quot.sound` und 232-mal `propext` und `Quot.sound`. Ein vollständiger Neubau des Git-Projekts ist damit nicht verbunden.

Zur Reproduktion beide Quellordner in ein gemeinsames temporäres Modulverzeichnis kopieren, die Projektziele aus `../relational_motion/targets.txt` bauen, die Module in der Reihenfolge der `checking`-Zeilen von combined.txt kompilieren und mit leanchecker prüfen. Die [Quellliste](modules.tsv) enthält die SHA-256-Werte. Die Skripte für die ergänzenden Rechenkontrollen gehören zum separaten Prüfpaket. Die Tests zählen Rechenbedingungen, keine unabhängigen Messungen.

Zur Einordnung dienen Ahlbrecht et al., [Bound Molecules in an Interacting Quantum Walk](https://arxiv.org/abs/1105.1051), und Bisio et al., [Solutions of a two-particle interacting quantum walk](https://arxiv.org/abs/1804.08508). Diese Arbeiten untersuchen Bindung und Zweikörperlösungen in bereits gewählten diskreten Modellen. Die hiesige reflektierende Kontaktkante, der elastische Ω-Lift und die Auswahl ihrer physikalischen Bedeutung müssen eigenständig gerechtfertigt werden.
